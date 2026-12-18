from pathlib import Path
import sys, json
import os
BASE = Path(__file__).resolve().parents[1]
os.chdir(BASE)
Path('tmp').mkdir(exist_ok=True)
browser_binary=os.environ.get('CHROME_PATH')
if not browser_binary and Path('C:/Program Files/Google/Chrome/Application/chrome.exe').is_file():
    browser_binary='C:/Program Files/Google/Chrome/Application/chrome.exe'
from playwright.sync_api import sync_playwright
url=Path("revision/phase3/audit.html").absolute().as_uri()
audit=json.loads(Path("revision/reports/phase3/direction.json").read_bytes())
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=browser_binary,headless=True)
    for name,w,h in [("desktop",1120,1080),("mobile",390,820),("tablet",810,930)]:
        p=browser.new_page(viewport={"width":w,"height":h},offline=True)
        bad=[]
        p.on("pageerror",lambda e:bad.append(str(e)))
        p.on("request",lambda r:bad.append(r.url) if not r.url.startswith("file:") else None)
        p.set_default_timeout(3000)
        p.goto(url)
        assert p.locator("#id").inner_text()=="668b40b5e35e"
        assert "222" in p.locator("#reason").inner_text()
        p.screenshot(path="tmp/audit-"+name+".png",full_page=True)
        for m,r in audit["models"].items():
            p.locator("#model").select_option(m)
            assert p.locator("#comparison").is_visible()==(m in audit["reuse_existing_candidate_k1"])
            if p.locator("#comparison").is_visible():
                for k,v in audit["reuse_existing_candidate_k1"][m]["same_draft_controls"].items():
                    cells=p.locator(f'[data-policy="{k}"] td').all_inner_texts()[1:]
                    assert list(map(int,cells))==[v[x] for x in ('questions','sessions','wrong_behavior','wrong_table','exposed')]
            for tag in ("ask","hidden","target","ok","other","all"):
                p.locator('[data-k="'+tag+'"]').click()
                assert p.evaluate("document.documentElement.scrollWidth <= innerWidth")
                n=int(p.locator('[data-k="'+tag+'"] b').inner_text())
                assert p.locator("#empty").is_visible()==(n==0)
                if n>1:
                    i=p.locator("#id").inner_text()
                    p.locator("#prev").click()
                    assert p.locator("#num").inner_text()==f"{n} / {n}"
                    p.locator("#next").click()
                    assert p.locator("#id").inner_text()==i
            if name=="desktop":
                got=p.evaluate("""() => {let s=[];for(let i=0;i<120;i++){
                const id=document.querySelector('#id').innerText,reason=document.querySelector('#reason').innerText;
                if(!reason || document.body.innerText.includes("undefined"))throw Error(id);s.push(id);document.querySelector('#next').click()}return s}""")
                assert len(set(got))==120
        assert not bad,bad
        print("PASS",name,"all 6 model choices, all 6 filters, all controls")
        p.close()
    browser.close()
