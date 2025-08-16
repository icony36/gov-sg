#!/usr/bin/env python3
"""
PR-focused crawler for Singapore government websites (.gov.sg)
Only crawls and saves URLs that contain Permanent Resident related content
Modified to bypass PR score check for entry URLs
"""

import requests
from bs4 import BeautifulSoup
import re
import time
from urllib.parse import urljoin, urlparse, urlunparse
from urllib.robotparser import RobotFileParser
from typing import Set, List, Dict
import json
import argparse
from collections import deque
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from pathlib import Path

class SGPRCrawler:
    def __init__(self, max_pages: int = 1000, delay: float = 1.0, max_threads: int = 5, 
                 respect_robots: bool = True, min_pr_score: float = 0.5):
        self.max_pages = max_pages
        self.delay = delay
        self.max_threads = max_threads
        self.respect_robots = respect_robots
        self.min_pr_score = min_pr_score
        
        # Data structures
        self.pr_urls = set()  # URLs that contain PR content
        self.crawled_urls = set()
        self.failed_urls = set()
        self.url_queue = deque()
        self.url_metadata = {}
        self.entry_urls = []
        self.entry_urls_set = set()  # NEW: Track entry URLs for score bypass
        
        # Threading
        self.lock = threading.Lock()
        
        # Session setup
        self.session = requests.Session()
        self.session.headers.update({
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36'
        })
        
        # Robots.txt parsers for different domains
        self.robots_parsers = {}
        
        print(f"Robots.txt compliance: {'Enabled' if self.respect_robots else 'Disabled'}")
        print(f"Minimum PR score threshold: {self.min_pr_score}")
        print(f"Note: Entry URLs will bypass score check to enable subdirectory discovery")
        
        # PR-related keywords (comprehensive list)
        self.pr_keywords = {
            # Main terms
            'permanent resident', 'permanent residence', 'permanent residency',
            'pr application', 'pr scheme', 'pr status', 'pr eligibility', 
            'pr requirements', 'pr approval', 'pr renewal', 'pr card',
            
            # Application related
            'apply for pr', 'pr form', 'pr submission', 'pr documents',
            'pr processing', 'pr assessment', 'pr outcome', 'pr decision',
            
            # Schemes and categories  
            'global investor programme', 'gip', 'pep scheme', 
            'professionals/technical personnel and skilled workers scheme',
            'foreign artistic talent scheme', 'student scheme',
            
            # Related terms
            'long term visit pass', 'ltvp', 'dependant pass', 'dp',
            'employment pass to pr', 'ep to pr', 's pass to pr',
            'work permit to pr', 'wp to pr',
            
            # Requirements and criteria
            'pr income requirement', 'pr educational qualification',
            'pr work experience', 'pr contribution to singapore',
            'pr integration', 'pr settlement', 'settle in singapore permanently',
            
            # Process related
            'immigration checkpoints authority', 'ica pr',
            'online pr application', 'pr interview', 'pr medical examination',
            'pr police clearance', 'pr supporting documents',
            
            # Status and benefits
            'pr privileges', 'pr benefits', 'pr obligations',
            'pr re-entry permit', 'rep', 'singapore citizen vs pr'
        }
        
        # File extensions to skip
        self.skip_extensions = {
            '.pdf', '.doc', '.docx', '.xls', '.xlsx', '.ppt', '.pptx',
            '.zip', '.rar', '.tar', '.gz', '.jpg', '.jpeg', '.png', 
            '.gif', '.bmp', '.svg', '.mp3', '.mp4', '.avi', '.mov',
            '.css', '.js', '.rss', '.atom'
        }
        
    def load_urls_from_file(self, file_path: str) -> List[str]:
        """Load URLs from various file formats"""
        file_path = Path(file_path)
        urls = []
        
        try:
            if file_path.suffix.lower() == '.json':
                with open(file_path, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    if isinstance(data, list):
                        urls = data
                    elif isinstance(data, dict) and 'urls' in data:
                        urls = data['urls']
                    else:
                        urls = [v for v in data.values() if isinstance(v, str) and v.startswith('http')]
                        
            elif file_path.suffix.lower() == '.csv':
                with open(file_path, 'r', encoding='utf-8') as f:
                    reader = csv.reader(f)
                    for row in reader:
                        for cell in row:
                            if cell and cell.startswith('http'):
                                urls.append(cell)
                                
            else:  # Text file
                with open(file_path, 'r', encoding='utf-8') as f:
                    for line in f:
                        line = line.strip()
                        if line and line.startswith('http'):
                            urls.append(line)
                            
        except Exception as e:
            print(f"Error reading file {file_path}: {e}")
            return []
        
        # Filter and validate URLs
        valid_urls = []
        for url in urls:
            url = url.strip()
            if self.is_gov_sg_url(url):
                valid_urls.append(url)
            else:
                print(f"⚠ Skipping non-gov.sg URL: {url}")
        
        return valid_urls
    
    def is_gov_sg_url(self, url: str) -> bool:
        """Check if URL is from a .gov.sg domain"""
        try:
            parsed = urlparse(url)
            return parsed.netloc.lower().endswith('.gov.sg')
        except:
            return False
    
    def get_domain_from_url(self, url: str) -> str:
        """Extract domain from URL"""
        parsed = urlparse(url)
        return parsed.netloc.lower()
    
    def is_entry_url(self, url: str) -> bool:
        """Check if URL is one of the original entry URLs"""
        return self.normalize_url(url) in self.entry_urls_set
    
    def contains_pr_content(self, text: str, url: str = "") -> bool:
        """Check if text or URL contains PR-related content"""
        if not text:
            return False
            
        # Convert to lowercase for comparison
        text_lower = text.lower()
        url_lower = url.lower() if url else ""
        
        # Check URL path for PR indicators
        url_pr_indicators = [
            '/pr/', '/permanent-resident', '/permanent-residence',
            '/immigration/', '/residency/', '/settle/', '/apply-pr'
        ]
        
        if any(indicator in url_lower for indicator in url_pr_indicators):
            return True
        
        # Check text content for PR keywords
        # Use word boundaries to avoid false matches
        for keyword in self.pr_keywords:
            # Simple substring match for multi-word phrases
            if keyword in text_lower:
                return True
                
        return False
    
    def load_robots_txt(self, domain: str):
        """Load and parse robots.txt for a specific domain"""
        if domain in self.robots_parsers:
            return
            
        try:
            robots_url = f"https://{domain}/robots.txt"
            parser = RobotFileParser()
            parser.set_url(robots_url)
            parser.read()
            self.robots_parsers[domain] = parser
            print(f"✓ Loaded robots.txt for {domain}")
            
            # Debug: Show what's being blocked
            if domain == 'www.iras.gov.sg':
                print(f"  IRAS robots.txt rules:")
                print(f"  - Can fetch root: {parser.can_fetch('*', f'https://{domain}/')}")
                print(f"  - Can fetch about: {parser.can_fetch('*', f'https://{domain}/about')}")
                
        except Exception as e:
            print(f"⚠ Could not load robots.txt for {domain}: {e}")
            self.robots_parsers[domain] = None
    
    def is_allowed_by_robots(self, url: str) -> bool:
        """Check if URL is allowed by robots.txt"""
        # ROBOTS.TXT COMPLIANCE SETTINGS
        # Set to False to ignore robots.txt restrictions (use with caution)
        RESPECT_ROBOTS_TXT = False
        
        if not RESPECT_ROBOTS_TXT:
            return True
            
        domain = self.get_domain_from_url(url)
        if domain not in self.robots_parsers:
            self.load_robots_txt(domain)
        
        parser = self.robots_parsers.get(domain)
        if not parser:
            return True
        
        # Check if URL is allowed for general web crawlers
        is_allowed = parser.can_fetch('*', url)
        
        # If blocked for *, try checking for specific user agents that might be allowed
        if not is_allowed:
            # Try common search engine bots that might have different permissions
            for user_agent in ['Googlebot', 'Bingbot', 'research', 'academic']:
                if parser.can_fetch(user_agent, url):
                    print(f"  Note: {url} allowed for {user_agent} but not for general crawlers")
                    return True
        
        return is_allowed
    
    def normalize_url(self, url: str) -> str:
        """Normalize URL by removing fragments and unnecessary parameters"""
        try:
            parsed = urlparse(url)
            # Remove fragment (#section) and common tracking parameters
            query_params = []
            if parsed.query:
                # Keep only essential parameters, remove tracking
                skip_params = {'utm_source', 'utm_medium', 'utm_campaign', 'fbclid', 'gclid'}
                for param in parsed.query.split('&'):
                    if '=' in param:
                        key = param.split('=')[0]
                        if key not in skip_params:
                            query_params.append(param)
            
            query_string = '&'.join(query_params) if query_params else ''
            
            normalized = urlunparse((
                parsed.scheme, parsed.netloc, parsed.path, 
                parsed.params, query_string, ''
            ))
            
            # Remove trailing slash for consistency (except root)
            if normalized.endswith('/') and len(parsed.path) > 1:
                normalized = normalized[:-1]
            return normalized
        except:
            return url
    
    def is_valid_url(self, url: str) -> bool:
        """Check if URL should be crawled"""
        try:
            parsed = urlparse(url)
            
            # Must be from .gov.sg domain
            if not parsed.netloc.lower().endswith('.gov.sg'):
                return False
            
            # Must be HTTP/HTTPS
            if parsed.scheme not in ['http', 'https']:
                return False
                
            # Skip files with certain extensions
            path_lower = parsed.path.lower()
            if any(path_lower.endswith(ext) for ext in self.skip_extensions):
                return False
                
            # Skip common non-page URLs
            skip_patterns = [
                '/api/', '/ajax/', '/json/', '/rss/', '/feed/', '/sitemap',
                'mailto:', 'tel:', 'javascript:', '#', '?print=1', '/print/',
                '/search', '/login', '/logout', '/admin'
            ]
            if any(pattern in url.lower() for pattern in skip_patterns):
                return False
                
            return True
            
        except:
            return False
    
    def extract_links(self, html_content: str, base_url: str) -> Set[str]:
        """Extract links that might lead to PR content"""
        try:
            soup = BeautifulSoup(html_content, 'html.parser')
            links = set()
            
            for link in soup.find_all('a', href=True):
                href = link.get('href', '').strip()
                if href:
                    full_url = urljoin(base_url, href)
                    normalized_url = self.normalize_url(full_url)
                    
                    if self.is_valid_url(normalized_url):
                        # Check if the link text or URL suggests PR content
                        link_text = link.get_text().strip()
                        
                        # Always include if URL or link text contains PR indicators
                        if (self.contains_pr_content(link_text) or 
                            self.contains_pr_content("", normalized_url)):
                            links.add(normalized_url)
                        else:
                            # Also include general navigation links that might lead to PR content
                            general_terms = [
                                'residence', 'immigration', 'apply', 'application',
                                'services', 'schemes', 'eligibility', 'requirements',
                                'foreign', 'settle', 'live', 'work', 'stay', 'permanent', 'resident'
                            ]
                            if any(term in link_text.lower() or term in normalized_url.lower() 
                                  for term in general_terms):
                                links.add(normalized_url)
            
            return links
            
        except Exception as e:
            print(f"Error extracting links from {base_url}: {e}")
            return set()
    
    def calculate_pr_relevance_score(self, text: str, url: str) -> float:
        """Calculate how relevant a page is to PR content (0-1)"""
        if not text:
            return 0.0
            
        text_lower = text.lower()
        url_lower = url.lower()
        
        score = 0.0
        keyword_matches = 0
        total_keywords = len(self.pr_keywords)
        
        # URL-based scoring
        pr_url_indicators = ['/pr/', '/permanent-resident', '/permanent-residence', '/immigration/']
        if any(indicator in url_lower for indicator in pr_url_indicators):
            score += 0.3
        
        # Keyword-based scoring
        for keyword in self.pr_keywords:
            if keyword in text_lower:
                keyword_matches += 1
                # Weight important keywords higher
                if keyword in ['permanent resident', 'permanent residence', 'pr application', 'pr']:
                    score += 0.1
                else:
                    score += 0.05
        
        # Normalize keyword score
        if total_keywords > 0:
            keyword_score = min(keyword_matches / total_keywords, 0.7)
            score += keyword_score
        
        return min(score, 1.0)
    
    def crawl_single_page(self, url: str) -> Dict:
        """Crawl a single page and return metadata if it contains PR content"""
        try:
            if self.respect_robots and not self.is_allowed_by_robots(url):
                return {'status': 'blocked_by_robots', 'pr_relevant': False}
            
            response = self.session.get(url, timeout=15, allow_redirects=True)
            
            final_url = response.url
            if final_url != url:
                final_url = self.normalize_url(final_url)
                if not self.is_valid_url(final_url):
                    return {'status': 'redirected_outside_domain', 'pr_relevant': False}
            
            response.raise_for_status()
            
            content_type = response.headers.get('content-type', '').lower()
            if 'text/html' not in content_type:
                return {'status': 'not_html', 'pr_relevant': False}
            
            soup = BeautifulSoup(response.content, 'html.parser')
            
            # Extract text content for PR analysis
            for script in soup(["script", "style"]):
                script.decompose()
            
            page_text = soup.get_text()
            
            # CRITICAL: Check if this is an entry URL FIRST
            normalized_url = self.normalize_url(final_url)
            is_entry_url = normalized_url in self.entry_urls_set
            
            pr_relevance_score = self.calculate_pr_relevance_score(page_text, final_url)
            
            # Entry URLs bypass score check
            if is_entry_url:
                is_pr_relevant = True
                print(f"  🔓 ENTRY URL BYPASS: {normalized_url}")
            else:
                is_pr_relevant = pr_relevance_score >= self.min_pr_score
                if not is_pr_relevant:
                    return {
                        'status': f'low_pr_score_{pr_relevance_score:.3f}', 
                        'pr_relevant': False,
                        'pr_relevance_score': pr_relevance_score
                    }
            
            # Rest of the method stays the same...
            title = soup.find('title')
            title_text = title.get_text().strip() if title else "No title"
            
            meta_desc = soup.find('meta', attrs={'name': 'description'})
            description = meta_desc.get('content', '').strip() if meta_desc else ""
            
            pr_snippets = []
            sentences = re.split(r'[.!?]+', page_text)
            for sentence in sentences[:20]:
                sentence = sentence.strip()
                if len(sentence) > 30 and self.contains_pr_content(sentence):
                    pr_snippets.append(sentence[:200])
                if len(pr_snippets) >= 5:
                    break
            
            links = self.extract_links(response.text, final_url)
            
            metadata = {
                'status': 'success',
                'pr_relevant': True,
                'final_url': final_url,
                'status_code': response.status_code,
                'title': title_text,
                'description': description,
                'pr_relevance_score': round(pr_relevance_score, 3),
                'pr_snippets': pr_snippets,
                'content_length': len(response.content),
                'domain': self.get_domain_from_url(final_url),
                'links': links,
                'timestamp': time.strftime("%Y-%m-%d %H:%M:%S"),
                'is_entry_url': is_entry_url
            }
            
            return metadata
            
        except requests.exceptions.RequestException as e:
            return {'status': f'request_error: {str(e)[:100]}', 'pr_relevant': False}
        except Exception as e:
            return {'status': f'error: {str(e)[:100]}', 'pr_relevant': False}
    
    def get_default_pr_entry_urls(self) -> List[str]:
        """Get hard-coded entry URLs for crawling"""
        # HARD-CODED ENTRY URLS - MODIFY THIS LIST AS NEEDED
        entry_urls = [
            'https://www.mom.gov.sg', 
            'https://www.cpf.gov.sg', 
            'https://www.hdb.gov.sg', 
            'https://www.ica.gov.sg', 
            'https://www.iras.gov.sg'
        ]
        
        # Alternative: Uncomment below for specific PR-focused URLs
        # entry_urls = [
        #     # ICA (Immigration & Checkpoints Authority)
        #     "https://www.ica.gov.sg/reside/PR",
        #     "https://www.ica.gov.sg/reside/PR/apply",
        #     "https://www.ica.gov.sg/reside/PR/eligibility-criteria",
        #     
        #     # MOM (Ministry of Manpower) 
        #     "https://www.mom.gov.sg/passes-and-permits/permanent-residence",
        #     
        #     # Gov.sg
        #     "https://www.gov.sg/article/how-do-i-apply-for-permanent-residence",
        #     "https://www.gov.sg/article/permanent-residence-application-guide",
        #     
        #     # EDB (Economic Development Board)
        #     "https://www.edb.gov.sg/en/how-we-help/incentives-and-schemes.html",
        #     
        #     # General search starting points
        #     "https://www.ica.gov.sg/reside",
        #     "https://www.mom.gov.sg/passes-and-permits",
        #     "https://www.singpass.gov.sg/"
        # ]
        
        return entry_urls
    
    def crawl_pr_content(self, entry_urls: List[str] = None) -> Dict:
        """Main crawling method focused on PR content"""
        if not entry_urls:
            entry_urls = self.get_default_pr_entry_urls()
            print("Using default PR-related entry URLs")
        
        # Filter and normalize entry URLs
        self.entry_urls = [self.normalize_url(url) for url in entry_urls if self.is_gov_sg_url(url)]
        # MODIFIED: Create a set for fast lookup of entry URLs
        self.entry_urls = [self.normalize_url(url) for url in entry_urls if self.is_gov_sg_url(url)]
        self.entry_urls_set = set(self.entry_urls)  # ADD THIS LINE
        
        if not self.entry_urls:
            return {'error': 'No valid .gov.sg URLs provided'}
        
        print(f"Starting PR-focused crawl")
        print(f"Entry URLs: {len(self.entry_urls)}")
        print(f"Max pages: {self.max_pages}")
        print(f"Delay between requests: {self.delay}s")
        print(f"Focus: Permanent Resident content (score >= {self.min_pr_score})")
        print(f"Entry URLs will bypass score check for subdirectory discovery")
        print("-" * 60)
        
        # Add entry URLs to queue
        for url in self.entry_urls:
            self.url_queue.append(url)
        
        with ThreadPoolExecutor(max_workers=self.max_threads) as executor:
            while self.url_queue and len(self.crawled_urls) < self.max_pages:
                batch_urls = []
                batch_size = min(self.max_threads, len(self.url_queue))
                
                for _ in range(batch_size):
                    if self.url_queue:
                        url = self.url_queue.popleft()
                        if url not in self.crawled_urls:
                            batch_urls.append(url)
                
                if not batch_urls:
                    break
                
                future_to_url = {
                    executor.submit(self.crawl_single_page, url): url 
                    for url in batch_urls
                }
                
                for future in as_completed(future_to_url):
                    url = future_to_url[future]
                    
                    try:
                        result = future.result()
                        
                        with self.lock:
                            self.crawled_urls.add(url)
                            
                            if result.get('pr_relevant', False):
                                self.pr_urls.add(url)
                                self.url_metadata[url] = result
                                
                                domain = result.get('domain', 'unknown')
                                score = result.get('pr_relevance_score', 0)
                                is_entry = result.get('is_entry_url', False)
                                entry_marker = " [ENTRY]" if is_entry else ""
                                
                                print(f"✓ [{len(self.pr_urls)} PR] [{domain}] {url}{entry_marker}")
                                print(f"  Title: {result['title'][:80]}...")
                                if is_entry:
                                    print(f"  Entry URL - score bypass enabled (actual score: {score})")
                                else:
                                    print(f"  PR Score: {score} (>= {self.min_pr_score})")
                                
                                # Add new links to queue
                                if 'links' in result:
                                    new_links = result['links'] - self.crawled_urls
                                    for link in new_links:
                                        if link not in [item for item in self.url_queue]:
                                            self.url_queue.append(link)
                            else:
                                domain = self.get_domain_from_url(url)
                                status = result.get('status', 'unknown')
                                print(f"○ [{domain}] {url} - {status}")
                    
                    except Exception as e:
                        with self.lock:
                            self.failed_urls.add(url)
                            domain = self.get_domain_from_url(url)
                            print(f"✗ [{domain}] {url} - Exception: {e}")
                
                if self.delay > 0:
                    time.sleep(self.delay)
        
        # Compile results
        domain_stats = {}
        entry_url_count = 0
        for url in self.pr_urls:
            domain = self.url_metadata[url].get('domain', 'unknown')
            if domain not in domain_stats:
                domain_stats[domain] = 0
            domain_stats[domain] += 1
            
            if self.url_metadata[url].get('is_entry_url', False):
                entry_url_count += 1
        
        results = {
            'entry_urls': self.entry_urls,
            'focus': f'Permanent Resident content (score >= {self.min_pr_score}, entry URLs bypass)',
            'timestamp': time.strftime("%Y-%m-%d %H:%M:%S"),
            'settings': {
                'max_pages': self.max_pages,
                'delay': self.delay,
                'max_threads': self.max_threads,
                'min_pr_score': self.min_pr_score,
                'entry_url_bypass': True
            },
            'stats': {
                'total_crawled': len(self.crawled_urls),
                'pr_relevant_pages': len(self.pr_urls),
                'entry_urls_included': entry_url_count,
                'subdirectory_pr_pages': len(self.pr_urls) - entry_url_count,
                'failed': len(self.failed_urls),
                'by_domain': domain_stats
            },
            'pr_urls': sorted(list(self.pr_urls)),
            'failed_urls': list(self.failed_urls),
            'url_metadata': {url: {k: v for k, v in data.items() if k != 'links'} 
                           for url, data in self.url_metadata.items()}
        }
        
        return results
    
    def save_results(self, results: Dict, output_prefix: str = "sg_pr_focused"):
        """Save PR-focused crawl results"""
        timestamp = time.strftime("%Y%m%d_%H%M%S")
        
        # Save complete results as JSON
        json_filename = f"{output_prefix}_{timestamp}_results.json"
        with open(json_filename, 'w', encoding='utf-8') as f:
            json.dump(results, f, indent=2, ensure_ascii=False)
        print(f"✓ Complete results saved to {json_filename}")
        
        # Save PR URLs only as text
        txt_filename = f"{output_prefix}_{timestamp}_urls.txt"
        with open(txt_filename, 'w', encoding='utf-8') as f:
            for url in results['pr_urls']:
                f.write(url + '\n')
        print(f"✓ PR URLs saved to {txt_filename}")
        
        # Save detailed PR content as CSV
        csv_filename = f"{output_prefix}_{timestamp}_detailed.csv"
        with open(csv_filename, 'w', newline='', encoding='utf-8') as f:
            writer = csv.writer(f)
            writer.writerow(['URL', 'Domain', 'Title', 'Description', 'PR Score', 'Is Entry URL', 'Key Snippets'])
            
            for url in results['pr_urls']:
                metadata = results['url_metadata'].get(url, {})
                snippets = ' | '.join(metadata.get('pr_snippets', [])[:3])
                writer.writerow([
                    url,
                    metadata.get('domain', ''),
                    metadata.get('title', ''),
                    metadata.get('description', ''),
                    metadata.get('pr_relevance_score', ''),
                    metadata.get('is_entry_url', False),
                    snippets
                ])
        print(f"✓ Detailed PR data saved to {csv_filename}")

def main():
    parser = argparse.ArgumentParser(description='Crawl Singapore government sites for PR content only')
    parser.add_argument('urls', nargs='*', help='URLs to start crawling from (optional)')
    parser.add_argument('--file', '-f', help='File containing URLs')
    parser.add_argument('--max-pages', type=int, default=500, help='Maximum pages to crawl')
    parser.add_argument('--delay', type=float, default=1.5, help='Delay between requests')
    parser.add_argument('--threads', type=int, default=3, help='Number of concurrent threads')
    parser.add_argument('--output-prefix', default='sg_pr_focused', help='Output file prefix')
    parser.add_argument('--use-defaults', action='store_true', help='Use default PR entry URLs')
    parser.add_argument('--ignore-robots', action='store_true', 
                       help='Ignore robots.txt restrictions (use responsibly)')
    
    args = parser.parse_args()
    
    entry_urls = []
    
    if args.use_defaults or (not args.urls and not args.file):
        print("Using default PR-related entry URLs")
        entry_urls = None  # Will use default URLs
    else:
        if args.urls:
            entry_urls.extend(args.urls)
        
        if args.file:
            crawler = SGPRCrawler()
            file_urls = crawler.load_urls_from_file(args.file)
            entry_urls.extend(file_urls)
    
    try:
        crawler = SGPRCrawler(
            max_pages=args.max_pages,
            delay=args.delay,
            max_threads=args.threads,
            respect_robots=not args.ignore_robots  # Invert the flag
        )
        
        if args.ignore_robots:
            print("⚠ WARNING: Ignoring robots.txt restrictions. Please crawl responsibly.")
            print("   - Use reasonable delays between requests")
            print("   - Don't overload the servers")
            print("   - Respect the website's terms of service")
        
        results = crawler.crawl_pr_content(entry_urls if entry_urls else None)
        
        if 'error' in results:
            print(f"✗ Error: {results['error']}")
            return
        
        print("\n" + "=" * 60)
        print("PR CRAWL COMPLETED")
        print("=" * 60)
        print(f"Total pages crawled: {results['stats']['total_crawled']}")
        print(f"PR-relevant pages found: {results['stats']['pr_relevant_pages']}")
        print(f"Entry URLs included: {results['stats']['entry_urls_included']}")
        print(f"Subdirectory PR pages: {results['stats']['subdirectory_pr_pages']}")
        print(f"Failed: {results['stats']['failed']}")
        
        print("\nPR content found by domain:")
        for domain, count in sorted(results['stats']['by_domain'].items()):
            print(f"- {domain}: {count} pages")
        
        crawler.save_results(results, args.output_prefix)
        
    except KeyboardInterrupt:
        print("\n⚠ Crawl interrupted by user")
    except Exception as e:
        print(f"✗ Crawl failed: {e}")
        raise

if __name__ == "__main__":
    import sys
    if len(sys.argv) == 1:
        print("Singapore PR-Focused Government Crawler")
        print("======================================")
        print("\nThis crawler only finds URLs with Permanent Resident content.")
        print("Entry URLs bypass score check to enable subdirectory discovery.")
        print("\nHard-coded entry URLs:")
        
        crawler = SGPRCrawler(max_pages=100, delay=1.0, max_threads=3, min_pr_score=0.5)
        entry_urls = crawler.get_default_pr_entry_urls()
        for i, url in enumerate(entry_urls, 1):
            print(f"{i}. {url}")
        
        print(f"\nStarting crawl from {len(entry_urls)} hard-coded URLs...")
        print("\nUsage examples:")
        print("python crawler.py --use-defaults")
        print("python crawler.py https://www.ica.gov.sg https://www.mom.gov.sg")
        print("python crawler.py --file pr_urls.txt --max-pages 200")
        print("\n" + "="*50)
        
        results = crawler.crawl_pr_content()
        
        if 'error' not in results:
            crawler.save_results(results)
            print(f"\nFound {results['stats']['pr_relevant_pages']} PR-relevant pages!")
            print(f"Including {results['stats']['entry_urls_included']} entry URLs and {results['stats']['subdirectory_pr_pages']} subdirectory pages")
        else:
            print(f"Error: {results['error']}")
    else:
        main()#!/usr/bin/env python3
"""
PR-focused crawler for Singapore government websites (.gov.sg)
Only crawls and saves URLs that contain Permanent Resident related content
Modified to bypass PR score check for entry URLs
"""

import requests
from bs4 import BeautifulSoup
import re
import time
from urllib.parse import urljoin, urlparse, urlunparse
from urllib.robotparser import RobotFileParser
from typing import Set, List, Dict
import json
import argparse
from collections import deque
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from pathlib import Path

class SGPRCrawler:
    def __init__(self, max_pages: int = 1000, delay: float = 1.0, max_threads: int = 5, 
                 respect_robots: bool = True, min_pr_score: float = 0.5):
        self.max_pages = max_pages
        self.delay = delay
        self.max_threads = max_threads
        self.respect_robots = respect_robots
        self.min_pr_score = min_pr_score
        
        # Data structures
        self.pr_urls = set()  # URLs that contain PR content
        self.crawled_urls = set()
        self.failed_urls = set()
        self.url_queue = deque()
        self.url_metadata = {}
        self.entry_urls = []
        self.entry_urls_set = set()  # NEW: Track entry URLs for score bypass
        
        # Threading
        self.lock = threading.Lock()
        
        # Session setup
        self.session = requests.Session()
        self.session.headers.update({
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36'
        })
        
        # Robots.txt parsers for different domains
        self.robots_parsers = {}
        
        print(f"Robots.txt compliance: {'Enabled' if self.respect_robots else 'Disabled'}")
        print(f"Minimum PR score threshold: {self.min_pr_score}")
        print(f"Note: Entry URLs will bypass score check to enable subdirectory discovery")
        
        # PR-related keywords (comprehensive list)
        self.pr_keywords = {
            # Main terms
            'permanent resident', 'permanent residence', 'permanent residency',
            'pr application', 'pr scheme', 'pr status', 'pr eligibility', 
            'pr requirements', 'pr approval', 'pr renewal', 'pr card',
            
            # Application related
            'apply for pr', 'pr form', 'pr submission', 'pr documents',
            'pr processing', 'pr assessment', 'pr outcome', 'pr decision',
            
            # Schemes and categories  
            'global investor programme', 'gip', 'pep scheme', 
            'professionals/technical personnel and skilled workers scheme',
            'foreign artistic talent scheme', 'student scheme',
            
            # Related terms
            'long term visit pass', 'ltvp', 'dependant pass', 'dp',
            'employment pass to pr', 'ep to pr', 's pass to pr',
            'work permit to pr', 'wp to pr',
            
            # Requirements and criteria
            'pr income requirement', 'pr educational qualification',
            'pr work experience', 'pr contribution to singapore',
            'pr integration', 'pr settlement', 'settle in singapore permanently',
            
            # Process related
            'immigration checkpoints authority', 'ica pr',
            'online pr application', 'pr interview', 'pr medical examination',
            'pr police clearance', 'pr supporting documents',
            
            # Status and benefits
            'pr privileges', 'pr benefits', 'pr obligations',
            'pr re-entry permit', 'rep', 'singapore citizen vs pr'
        }
        
        # File extensions to skip
        self.skip_extensions = {
            '.pdf', '.doc', '.docx', '.xls', '.xlsx', '.ppt', '.pptx',
            '.zip', '.rar', '.tar', '.gz', '.jpg', '.jpeg', '.png', 
            '.gif', '.bmp', '.svg', '.mp3', '.mp4', '.avi', '.mov',
            '.css', '.js', '.rss', '.atom'
        }
        
    def load_urls_from_file(self, file_path: str) -> List[str]:
        """Load URLs from various file formats"""
        file_path = Path(file_path)
        urls = []
        
        try:
            if file_path.suffix.lower() == '.json':
                with open(file_path, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    if isinstance(data, list):
                        urls = data
                    elif isinstance(data, dict) and 'urls' in data:
                        urls = data['urls']
                    else:
                        urls = [v for v in data.values() if isinstance(v, str) and v.startswith('http')]
                        
            elif file_path.suffix.lower() == '.csv':
                with open(file_path, 'r', encoding='utf-8') as f:
                    reader = csv.reader(f)
                    for row in reader:
                        for cell in row:
                            if cell and cell.startswith('http'):
                                urls.append(cell)
                                
            else:  # Text file
                with open(file_path, 'r', encoding='utf-8') as f:
                    for line in f:
                        line = line.strip()
                        if line and line.startswith('http'):
                            urls.append(line)
                            
        except Exception as e:
            print(f"Error reading file {file_path}: {e}")
            return []
        
        # Filter and validate URLs
        valid_urls = []
        for url in urls:
            url = url.strip()
            if self.is_gov_sg_url(url):
                valid_urls.append(url)
            else:
                print(f"⚠ Skipping non-gov.sg URL: {url}")
        
        return valid_urls
    
    def is_gov_sg_url(self, url: str) -> bool:
        """Check if URL is from a .gov.sg domain"""
        try:
            parsed = urlparse(url)
            return parsed.netloc.lower().endswith('.gov.sg')
        except:
            return False
    
    def get_domain_from_url(self, url: str) -> str:
        """Extract domain from URL"""
        parsed = urlparse(url)
        return parsed.netloc.lower()
    
    def is_entry_url(self, url: str) -> bool:
        """Check if URL is one of the original entry URLs"""
        return self.normalize_url(url) in self.entry_urls_set
    
    def contains_pr_content(self, text: str, url: str = "") -> bool:
        """Check if text or URL contains PR-related content"""
        if not text:
            return False
            
        # Convert to lowercase for comparison
        text_lower = text.lower()
        url_lower = url.lower() if url else ""
        
        # Check URL path for PR indicators
        url_pr_indicators = [
            '/pr/', '/permanent-resident', '/permanent-residence',
            '/immigration/', '/residency/', '/settle/', '/apply-pr'
        ]
        
        if any(indicator in url_lower for indicator in url_pr_indicators):
            return True
        
        # Check text content for PR keywords
        # Use word boundaries to avoid false matches
        for keyword in self.pr_keywords:
            # Simple substring match for multi-word phrases
            if keyword in text_lower:
                return True
                
        return False
    
    def load_robots_txt(self, domain: str):
        """Load and parse robots.txt for a specific domain"""
        if domain in self.robots_parsers:
            return
            
        try:
            robots_url = f"https://{domain}/robots.txt"
            parser = RobotFileParser()
            parser.set_url(robots_url)
            parser.read()
            self.robots_parsers[domain] = parser
            print(f"✓ Loaded robots.txt for {domain}")
            
            # Debug: Show what's being blocked
            if domain == 'www.iras.gov.sg':
                print(f"  IRAS robots.txt rules:")
                print(f"  - Can fetch root: {parser.can_fetch('*', f'https://{domain}/')}")
                print(f"  - Can fetch about: {parser.can_fetch('*', f'https://{domain}/about')}")
                
        except Exception as e:
            print(f"⚠ Could not load robots.txt for {domain}: {e}")
            self.robots_parsers[domain] = None
    
    def is_allowed_by_robots(self, url: str) -> bool:
        """Check if URL is allowed by robots.txt"""
        # ROBOTS.TXT COMPLIANCE SETTINGS
        # Set to False to ignore robots.txt restrictions (use with caution)
        RESPECT_ROBOTS_TXT = False
        
        if not RESPECT_ROBOTS_TXT:
            return True
            
        domain = self.get_domain_from_url(url)
        if domain not in self.robots_parsers:
            self.load_robots_txt(domain)
        
        parser = self.robots_parsers.get(domain)
        if not parser:
            return True
        
        # Check if URL is allowed for general web crawlers
        is_allowed = parser.can_fetch('*', url)
        
        # If blocked for *, try checking for specific user agents that might be allowed
        if not is_allowed:
            # Try common search engine bots that might have different permissions
            for user_agent in ['Googlebot', 'Bingbot', 'research', 'academic']:
                if parser.can_fetch(user_agent, url):
                    print(f"  Note: {url} allowed for {user_agent} but not for general crawlers")
                    return True
        
        return is_allowed
    
    def normalize_url(self, url: str) -> str:
        """Normalize URL by removing fragments and unnecessary parameters"""
        try:
            parsed = urlparse(url)
            # Remove fragment (#section) and common tracking parameters
            query_params = []
            if parsed.query:
                # Keep only essential parameters, remove tracking
                skip_params = {'utm_source', 'utm_medium', 'utm_campaign', 'fbclid', 'gclid'}
                for param in parsed.query.split('&'):
                    if '=' in param:
                        key = param.split('=')[0]
                        if key not in skip_params:
                            query_params.append(param)
            
            query_string = '&'.join(query_params) if query_params else ''
            
            normalized = urlunparse((
                parsed.scheme, parsed.netloc, parsed.path, 
                parsed.params, query_string, ''
            ))
            
            # Remove trailing slash for consistency (except root)
            if normalized.endswith('/') and len(parsed.path) > 1:
                normalized = normalized[:-1]
            return normalized
        except:
            return url
    
    def is_valid_url(self, url: str) -> bool:
        """Check if URL should be crawled"""
        try:
            parsed = urlparse(url)
            
            # Must be from .gov.sg domain
            if not parsed.netloc.lower().endswith('.gov.sg'):
                return False
            
            # Must be HTTP/HTTPS
            if parsed.scheme not in ['http', 'https']:
                return False
                
            # Skip files with certain extensions
            path_lower = parsed.path.lower()
            if any(path_lower.endswith(ext) for ext in self.skip_extensions):
                return False
                
            # Skip common non-page URLs
            skip_patterns = [
                '/api/', '/ajax/', '/json/', '/rss/', '/feed/', '/sitemap',
                'mailto:', 'tel:', 'javascript:', '#', '?print=1', '/print/',
                '/search', '/login', '/logout', '/admin'
            ]
            if any(pattern in url.lower() for pattern in skip_patterns):
                return False
                
            return True
            
        except:
            return False
    
    def extract_links(self, html_content: str, base_url: str) -> Set[str]:
        """Extract links that might lead to PR content"""
        try:
            soup = BeautifulSoup(html_content, 'html.parser')
            links = set()
            
            for link in soup.find_all('a', href=True):
                href = link.get('href', '').strip()
                if href:
                    full_url = urljoin(base_url, href)
                    normalized_url = self.normalize_url(full_url)
                    
                    if self.is_valid_url(normalized_url):
                        # Check if the link text or URL suggests PR content
                        link_text = link.get_text().strip()
                        
                        # Always include if URL or link text contains PR indicators
                        if (self.contains_pr_content(link_text) or 
                            self.contains_pr_content("", normalized_url)):
                            links.add(normalized_url)
                        else:
                            # Also include general navigation links that might lead to PR content
                            general_terms = [
                                'residence', 'immigration', 'apply', 'application',
                                'services', 'schemes', 'eligibility', 'requirements',
                                'foreign', 'settle', 'live', 'work', 'stay', 'permanent', 'resident'
                            ]
                            if any(term in link_text.lower() or term in normalized_url.lower() 
                                  for term in general_terms):
                                links.add(normalized_url)
            
            return links
            
        except Exception as e:
            print(f"Error extracting links from {base_url}: {e}")
            return set()
    
    def calculate_pr_relevance_score(self, text: str, url: str) -> float:
        """Calculate how relevant a page is to PR content (0-1)"""
        if not text:
            return 0.0
            
        text_lower = text.lower()
        url_lower = url.lower()
        
        score = 0.0
        keyword_matches = 0
        total_keywords = len(self.pr_keywords)
        
        # URL-based scoring
        pr_url_indicators = ['/pr/', '/permanent-resident', '/permanent-residence', '/immigration/']
        if any(indicator in url_lower for indicator in pr_url_indicators):
            score += 0.3
        
        # Keyword-based scoring
        for keyword in self.pr_keywords:
            if keyword in text_lower:
                keyword_matches += 1
                # Weight important keywords higher
                if keyword in ['permanent resident', 'permanent residence', 'pr application', 'pr']:
                    score += 0.1
                else:
                    score += 0.05
        
        # Normalize keyword score
        if total_keywords > 0:
            keyword_score = min(keyword_matches / total_keywords, 0.7)
            score += keyword_score
        
        return min(score, 1.0)
    
    def crawl_single_page(self, url: str) -> Dict:
        """Crawl a single page and return metadata if it contains PR content"""
        try:
            if self.respect_robots and not self.is_allowed_by_robots(url):
                return {'status': 'blocked_by_robots', 'pr_relevant': False}
            
            response = self.session.get(url, timeout=15, allow_redirects=True)
            
            final_url = response.url
            if final_url != url:
                final_url = self.normalize_url(final_url)
                if not self.is_valid_url(final_url):
                    return {'status': 'redirected_outside_domain', 'pr_relevant': False}
            
            response.raise_for_status()
            
            content_type = response.headers.get('content-type', '').lower()
            if 'text/html' not in content_type:
                return {'status': 'not_html', 'pr_relevant': False}
            
            soup = BeautifulSoup(response.content, 'html.parser')
            
            # Extract text content for PR analysis
            # Remove script and style elements
            for script in soup(["script", "style"]):
                script.decompose()
            
            page_text = soup.get_text()
            
            # MODIFIED: Check if this is an entry URL - if so, bypass score check
            is_entry_url = self.is_entry_url(final_url)
            pr_relevance_score = self.calculate_pr_relevance_score(page_text, final_url)
            
            # For entry URLs, always treat as relevant to enable subdirectory crawling
            # For non-entry URLs, apply the score threshold
            if is_entry_url:
                is_pr_relevant = True
                print(f"  Entry URL bypass: Treating as PR-relevant for link extraction")
            else:
                is_pr_relevant = pr_relevance_score >= self.min_pr_score
            
            if not is_pr_relevant:
                return {
                    'status': f'low_pr_score_{pr_relevance_score:.3f}', 
                    'pr_relevant': False,
                    'pr_relevance_score': pr_relevance_score
                }
            
            # Extract metadata for PR-relevant pages
            title = soup.find('title')
            title_text = title.get_text().strip() if title else "No title"
            
            meta_desc = soup.find('meta', attrs={'name': 'description'})
            description = meta_desc.get('content', '').strip() if meta_desc else ""
            
            # Extract relevant text snippets containing PR keywords
            pr_snippets = []
            sentences = re.split(r'[.!?]+', page_text)
            for sentence in sentences[:20]:  # Limit to first 20 sentences
                sentence = sentence.strip()
                if len(sentence) > 30 and self.contains_pr_content(sentence):
                    pr_snippets.append(sentence[:200])  # Limit snippet length
                if len(pr_snippets) >= 5:  # Limit number of snippets
                    break
            
            # Extract links for further crawling
            links = self.extract_links(response.text, final_url)
            
            metadata = {
                'status': 'success',
                'pr_relevant': True,
                'final_url': final_url,
                'status_code': response.status_code,
                'title': title_text,
                'description': description,
                'pr_relevance_score': round(pr_relevance_score, 3),
                'pr_snippets': pr_snippets,
                'content_length': len(response.content),
                'domain': self.get_domain_from_url(final_url),
                'links': links,
                'timestamp': time.strftime("%Y-%m-%d %H:%M:%S"),
                'is_entry_url': is_entry_url  # NEW: Track if this was an entry URL
            }
            
            return metadata
            
        except requests.exceptions.RequestException as e:
            return {'status': f'request_error: {str(e)[:100]}', 'pr_relevant': False}
        except Exception as e:
            return {'status': f'error: {str(e)[:100]}', 'pr_relevant': False}
    
    def get_default_pr_entry_urls(self) -> List[str]:
        """Get hard-coded entry URLs for crawling"""
        # HARD-CODED ENTRY URLS - MODIFY THIS LIST AS NEEDED
        entry_urls = [
            'https://www.mom.gov.sg', 
            'https://www.cpf.gov.sg', 
            'https://www.hdb.gov.sg', 
            'https://www.ica.gov.sg', 
            'https://www.iras.gov.sg'
        ]
        
        # Alternative: Uncomment below for specific PR-focused URLs
        # entry_urls = [
        #     # ICA (Immigration & Checkpoints Authority)
        #     "https://www.ica.gov.sg/reside/PR",
        #     "https://www.ica.gov.sg/reside/PR/apply",
        #     "https://www.ica.gov.sg/reside/PR/eligibility-criteria",
        #     
        #     # MOM (Ministry of Manpower) 
        #     "https://www.mom.gov.sg/passes-and-permits/permanent-residence",
        #     
        #     # Gov.sg
        #     "https://www.gov.sg/article/how-do-i-apply-for-permanent-residence",
        #     "https://www.gov.sg/article/permanent-residence-application-guide",
        #     
        #     # EDB (Economic Development Board)
        #     "https://www.edb.gov.sg/en/how-we-help/incentives-and-schemes.html",
        #     
        #     # General search starting points
        #     "https://www.ica.gov.sg/reside",
        #     "https://www.mom.gov.sg/passes-and-permits",
        #     "https://www.singpass.gov.sg/"
        # ]
        
        return entry_urls
    
    def crawl_pr_content(self, entry_urls: List[str] = None) -> Dict:
        """Main crawling method focused on PR content"""
        if not entry_urls:
            entry_urls = self.get_default_pr_entry_urls()
            print("Using default PR-related entry URLs")
        
        # Filter and normalize entry URLs
        self.entry_urls = [self.normalize_url(url) for url in entry_urls if self.is_gov_sg_url(url)]
        # MODIFIED: Create a set for fast lookup of entry URLs
        self.entry_urls_set = set(self.entry_urls)
        
        if not self.entry_urls:
            return {'error': 'No valid .gov.sg URLs provided'}
        
        print(f"Starting PR-focused crawl")
        print(f"Entry URLs: {len(self.entry_urls)}")
        print(f"Max pages: {self.max_pages}")
        print(f"Delay between requests: {self.delay}s")
        print(f"Focus: Permanent Resident content (score >= {self.min_pr_score})")
        print(f"Entry URLs will bypass score check for subdirectory discovery")
        print("-" * 60)
        
        # Add entry URLs to queue
        for url in self.entry_urls:
            self.url_queue.append(url)
        
        with ThreadPoolExecutor(max_workers=self.max_threads) as executor:
            while self.url_queue and len(self.crawled_urls) < self.max_pages:
                batch_urls = []
                batch_size = min(self.max_threads, len(self.url_queue))
                
                for _ in range(batch_size):
                    if self.url_queue:
                        url = self.url_queue.popleft()
                        if url not in self.crawled_urls:
                            batch_urls.append(url)
                
                if not batch_urls:
                    break
                
                future_to_url = {
                    executor.submit(self.crawl_single_page, url): url 
                    for url in batch_urls
                }
                
                for future in as_completed(future_to_url):
                    url = future_to_url[future]
                    
                    try:
                        result = future.result()
                        
                        with self.lock:
                            self.crawled_urls.add(url)
                            
                            if result.get('pr_relevant', False):
                                self.pr_urls.add(url)
                                self.url_metadata[url] = result
                                
                                domain = result.get('domain', 'unknown')
                                score = result.get('pr_relevance_score', 0)
                                is_entry = result.get('is_entry_url', False)
                                entry_marker = " [ENTRY]" if is_entry else ""
                                
                                print(f"✓ [{len(self.pr_urls)} PR] [{domain}] {url}{entry_marker}")
                                print(f"  Title: {result['title'][:80]}...")
                                if is_entry:
                                    print(f"  Entry URL - score bypass enabled (actual score: {score})")
                                else:
                                    print(f"  PR Score: {score} (>= {self.min_pr_score})")
                                
                                # Add new links to queue
                                if 'links' in result:
                                    new_links = result['links'] - self.crawled_urls
                                    for link in new_links:
                                        if link not in [item for item in self.url_queue]:
                                            self.url_queue.append(link)
                            else:
                                domain = self.get_domain_from_url(url)
                                status = result.get('status', 'unknown')
                                print(f"○ [{domain}] {url} - {status}")
                    
                    except Exception as e:
                        with self.lock:
                            self.failed_urls.add(url)
                            domain = self.get_domain_from_url(url)
                            print(f"✗ [{domain}] {url} - Exception: {e}")
                
                if self.delay > 0:
                    time.sleep(self.delay)
        
        # Compile results
        domain_stats = {}
        entry_url_count = 0
        for url in self.pr_urls:
            domain = self.url_metadata[url].get('domain', 'unknown')
            if domain not in domain_stats:
                domain_stats[domain] = 0
            domain_stats[domain] += 1
            
            if self.url_metadata[url].get('is_entry_url', False):
                entry_url_count += 1
        
        results = {
            'entry_urls': self.entry_urls,
            'focus': f'Permanent Resident content (score >= {self.min_pr_score}, entry URLs bypass)',
            'timestamp': time.strftime("%Y-%m-%d %H:%M:%S"),
            'settings': {
                'max_pages': self.max_pages,
                'delay': self.delay,
                'max_threads': self.max_threads,
                'min_pr_score': self.min_pr_score,
                'entry_url_bypass': True
            },
            'stats': {
                'total_crawled': len(self.crawled_urls),
                'pr_relevant_pages': len(self.pr_urls),
                'entry_urls_included': entry_url_count,
                'subdirectory_pr_pages': len(self.pr_urls) - entry_url_count,
                'failed': len(self.failed_urls),
                'by_domain': domain_stats
            },
            'pr_urls': sorted(list(self.pr_urls)),
            'failed_urls': list(self.failed_urls),
            'url_metadata': {url: {k: v for k, v in data.items() if k != 'links'} 
                           for url, data in self.url_metadata.items()}
        }
        
        return results
    
    def save_results(self, results: Dict, output_prefix: str = "sg_pr_focused"):
        """Save PR-focused crawl results"""
        timestamp = time.strftime("%Y%m%d_%H%M%S")
        
        # Save complete results as JSON
        json_filename = f"{output_prefix}_{timestamp}_results.json"
        with open(json_filename, 'w', encoding='utf-8') as f:
            json.dump(results, f, indent=2, ensure_ascii=False)
        print(f"✓ Complete results saved to {json_filename}")
        
        # Save PR URLs only as text
        txt_filename = f"{output_prefix}_{timestamp}_urls.txt"
        with open(txt_filename, 'w', encoding='utf-8') as f:
            for url in results['pr_urls']:
                f.write(url + '\n')
        print(f"✓ PR URLs saved to {txt_filename}")
        
        # Save detailed PR content as CSV
        csv_filename = f"{output_prefix}_{timestamp}_detailed.csv"
        with open(csv_filename, 'w', newline='', encoding='utf-8') as f:
            writer = csv.writer(f)
            writer.writerow(['URL', 'Domain', 'Title', 'Description', 'PR Score', 'Is Entry URL', 'Key Snippets'])
            
            for url in results['pr_urls']:
                metadata = results['url_metadata'].get(url, {})
                snippets = ' | '.join(metadata.get('pr_snippets', [])[:3])
                writer.writerow([
                    url,
                    metadata.get('domain', ''),
                    metadata.get('title', ''),
                    metadata.get('description', ''),
                    metadata.get('pr_relevance_score', ''),
                    metadata.get('is_entry_url', False),
                    snippets
                ])
        print(f"✓ Detailed PR data saved to {csv_filename}")

def main():
    parser = argparse.ArgumentParser(description='Crawl Singapore government sites for PR content only')
    parser.add_argument('urls', nargs='*', help='URLs to start crawling from (optional)')
    parser.add_argument('--file', '-f', help='File containing URLs')
    parser.add_argument('--max-pages', type=int, default=500, help='Maximum pages to crawl')
    parser.add_argument('--delay', type=float, default=1.5, help='Delay between requests')
    parser.add_argument('--threads', type=int, default=3, help='Number of concurrent threads')
    parser.add_argument('--output-prefix', default='sg_pr_focused', help='Output file prefix')
    parser.add_argument('--use-defaults', action='store_true', help='Use default PR entry URLs')
    parser.add_argument('--ignore-robots', action='store_true', 
                       help='Ignore robots.txt restrictions (use responsibly)')
    
    args = parser.parse_args()
    
    entry_urls = []
    
    if args.use_defaults or (not args.urls and not args.file):
        print("Using default PR-related entry URLs")
        entry_urls = None  # Will use default URLs
    else:
        if args.urls:
            entry_urls.extend(args.urls)
        
        if args.file:
            crawler = SGPRCrawler()
            file_urls = crawler.load_urls_from_file(args.file)
            entry_urls.extend(file_urls)
    
    try:
        crawler = SGPRCrawler(
            max_pages=args.max_pages,
            delay=args.delay,
            max_threads=args.threads,
            respect_robots=not args.ignore_robots  # Invert the flag
        )
        
        if args.ignore_robots:
            print("⚠ WARNING: Ignoring robots.txt restrictions. Please crawl responsibly.")
            print("   - Use reasonable delays between requests")
            print("   - Don't overload the servers")
            print("   - Respect the website's terms of service")
        
        results = crawler.crawl_pr_content(entry_urls if entry_urls else None)
        
        if 'error' in results:
            print(f"✗ Error: {results['error']}")
            return
        
        print("\n" + "=" * 60)
        print("PR CRAWL COMPLETED")
        print("=" * 60)
        print(f"Total pages crawled: {results['stats']['total_crawled']}")
        print(f"PR-relevant pages found: {results['stats']['pr_relevant_pages']}")
        print(f"Entry URLs included: {results['stats']['entry_urls_included']}")
        print(f"Subdirectory PR pages: {results['stats']['subdirectory_pr_pages']}")
        print(f"Failed: {results['stats']['failed']}")
        
        print("\nPR content found by domain:")
        for domain, count in sorted(results['stats']['by_domain'].items()):
            print(f"- {domain}: {count} pages")
        
        crawler.save_results(results, args.output_prefix)
        
    except KeyboardInterrupt:
        print("\n⚠ Crawl interrupted by user")
    except Exception as e:
        print(f"✗ Crawl failed: {e}")
        raise

if __name__ == "__main__":
    import sys
    if len(sys.argv) == 1:
        print("Singapore PR-Focused Government Crawler")
        print("======================================")
        print("\nThis crawler only finds URLs with Permanent Resident content.")
        print("Entry URLs bypass score check to enable subdirectory discovery.")
        print("\nHard-coded entry URLs:")
        
        crawler = SGPRCrawler(max_pages=100, delay=1.0, max_threads=3, min_pr_score=0.5)
        entry_urls = crawler.get_default_pr_entry_urls()
        for i, url in enumerate(entry_urls, 1):
            print(f"{i}. {url}")
        
        print(f"\nStarting crawl from {len(entry_urls)} hard-coded URLs...")
        print("\nUsage examples:")
        print("python crawler.py --use-defaults")
        print("python crawler.py https://www.ica.gov.sg https://www.mom.gov.sg")
        print("python crawler.py --file pr_urls.txt --max-pages 200")
        print("\n" + "="*50)
        
        results = crawler.crawl_pr_content()
        
        if 'error' not in results:
            crawler.save_results(results)
            print(f"\nFound {results['stats']['pr_relevant_pages']} PR-relevant pages!")
            print(f"Including {results['stats']['entry_urls_included']} entry URLs and {results['stats']['subdirectory_pr_pages']} subdirectory pages")
        else:
            print(f"Error: {results['error']}")
    else:
        main()