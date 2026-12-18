import sys
from pathlib import Path
import os
BASE = Path(__file__).resolve().parents[1]
os.chdir(BASE)
Path('tmp').mkdir(exist_ok=True)
browser_binary=os.environ.get('CHROME_PATH')
if not browser_binary and Path('C:/Program Files/Google/Chrome/Application/chrome.exe').is_file():
    browser_binary='C:/Program Files/Google/Chrome/Application/chrome.exe'
from playwright.sync_api import sync_playwright
url=Path("revision/phase3/demo.html").absolute().as_uri()
with sync_playwright() as pw:
    b=pw.chromium.launch(executable_path=browser_binary,headless=True)
    for version,(width,height) in {"desktop":(1200,940),"mobile":(390,845),"tablet":(820,870)}.items():
        p=b.new_page(viewport=dict(width=width,height=height),offline=True)
        bad=[]
        p.set_default_timeout(3000)
        p.on("pageerror",lambda e:bad.append(str(e)))
        p.on("request",lambda r:bad.append(r.url) if not r.url.startswith("file:") else None)
        p.goto(url)
        p.screenshot(path="tmp/"+version+".png",full_page=True)
        def check(n,t=None):
            assert p.locator("#ask").inner_text()==str(n)+"项",(p.locator("#ask").inner_text(),n)
            assert p.evaluate("document.documentElement.scrollWidth <= innerWidth"),version
            if t is not None: assert p.locator("#target").inner_text()==str(t)
        click=lambda sel:p.locator(sel).click()
        check(1,0)
        click('[data-budget="1"]')
        check(2,0)
        click('[data-budget="all"]')
        check(2,0)
        click('[data-scope="bindings"]')
        check(2,0)
        click('[data-i="0"][data-a="2"]')
        check(1,0)
        click('[data-i="1"][data-a="2"]')
        check(0,10)
        click('[data-case=release]')
        check(1,0)
        click('[data-i="1"][data-a="2"]')
        check(1,1)
        click('[data-i="0"][data-a="2"]')
        check(0,12)
        click('[data-case=locked]')
        check(0,40)
        click('[data-budget="all"]')
        check(0,40)
        click('[data-scope=bindings]')
        check(1,40)
        click('[data-i="0"][data-a="1"]')
        check(0,40)
        click('.reset:visible')
        check(1,40)
        assert not bad,bad
        print("PASS",version)
        p.close()
    b.close()
