from pathlib import Path
import json,sys
import os
BASE = Path(__file__).resolve().parents[1]
os.chdir(BASE)
Path('tmp').mkdir(exist_ok=True)
browser_binary=os.environ.get('CHROME_PATH')
if not browser_binary and Path('C:/Program Files/Google/Chrome/Application/chrome.exe').is_file():
    browser_binary='C:/Program Files/Google/Chrome/Application/chrome.exe'
from playwright.sync_api import sync_playwright
root=Path('frontiers')
r=json.loads((root/'comparison/results.json').read_bytes())
q=json.loads((root/'judging/results.json').read_bytes())['primary']['strategies']
s=json.loads((root/'stream_check/summary.json').read_bytes())
with sync_playwright() as pw:
    b=pw.chromium.launch(executable_path=browser_binary,headless=True)
    for name,w,h in [('desk',1190,1000),('mobile',390,850),('tablet',790,910)]:
        p=b.new_page(viewport=dict(width=w,height=h),offline=True)
        bad=[]
        p.on('pageerror',lambda e:bad.append(str(e)))
        p.on('request',lambda req:bad.append(req.url) if not req.url.startswith('file:') else None)
        p.set_default_timeout(3000)
        p.goto((root/'index.html').absolute().as_uri())
        def verify(page):
            assert not bad,bad
            assert p.evaluate("document.documentElement.scrollWidth<=innerWidth")
            assert p.locator('section:visible').count()==1 and p.locator('#'+page).is_visible()
            assert not any(z in p.locator('body').inner_text() for z in ('NaN','undefined','[object Object]'))
        verify('dialogue')
        p.screenshot(path='tmp/dialog-'+name+'.png',full_page=True)
        summary=json.loads((root/"history_review/matched.json").read_bytes())
        for split,v in summary.items():
            p.select_option('#dialogSplit',split)
            for band,d in v['groups'].items():
                p.select_option('#dialogBand',band)
                for cap in ('0','1'):
                    p.select_option('#dialogCap',cap)
                    expected=d['limited_F'] if cap=='1' else d['F']
                    got=p.locator('#dialogStats strong').all_inner_texts()
                    assert int(got[0].replace(',','').split()[0])==d['n']
                    assert int(got[1].replace(',','').split()[0])==expected-d['W']
                    assert [int(k.replace(',','').split()[0]) for k in p.locator('#dialogGraph .num').all_inner_texts()]==[d['W'],expected]
                    verify('dialogue')
        p.click('[data-tab="evidence"]')
        verify('evidence')
        p.screenshot(path='tmp/a-'+name+'.png',full_page=True)
        m1=json.loads((root/'comparison/marker_results.json').read_bytes())['multi_page_rows']
        m1.update(json.loads((root/'comparison/principal_results.json').read_bytes())['multi_page_rows'])
        m2=json.loads((root/'comparison/validity.json').read_bytes())['fever_test']['rows']['n3plus']
        panels=p.evaluate("""() => {
          let out={};
          for(let s of ['multi','n3plus']) {
           $('scope').value=s; out[s]={};
           for(let t of ['multi-bm25','mistral-multi','mistral-bm25']) {
            $('target').value=t; out[s][t]=[];
            for(let k=1;k<=100;++k){
             $('depth').value=k;$('depth').dispatchEvent(new Event('input'));
             if(+document.getElementById('depthLabel').innerText!==k)throw Error('depth');
             let rows=[...document.querySelectorAll('#markGraph .num')].map(e=>e.innerText.replaceAll(',','').split(' 至 ').map(Number));
             if(![...document.querySelectorAll('#markGraph .zero')].every(el=>el.offsetLeft>=-1 && el.offsetLeft < el.parentElement.offsetWidth))throw Error('zero out');
             out[s][t].push(rows);
            }
           }
          }
          return out;
        }""")
        for sc in panels:
            for tar,rows in panels[sc].items():
                for i,vals in enumerate(rows):
                    if sc=='multi': expected=[m1[key][tar][i][:2] for key in ('binary','one_bit_per_query','shortest','required','sufficient','principal')]
                    else: expected=[m2[tar][key][i][:2] for key in ('binary','required','sufficient','principal')]
                    assert vals==expected,(sc,tar,i,vals,expected)
        p.select_option('#scope','multi')
        p.select_option('#target','multi-bm25')
        p.click('#resetMarks')
        p.locator('#markCard').screenshot(path='tmp/marks-'+name+'.png',timeout=6000)
        verify('evidence')
        for k,res in r['difference_counts'].items():
            p.select_option('#cut',k)
            for key,d in res.items():
                p.select_option('#rank',key)
                text=p.locator('#rankStats strong').all_inner_texts()
                assert int(text[-1].replace(',',''))==d['complete_difference']
                rows=p.locator('#range .num').all_inner_texts()
                for i,t in enumerate(('binary','shortest','margins')):
                    assert list(map(int,rows[i].replace(',','').split(' 至 ')))==[d[t+'_low'],d[t+'_high']]
        for j,gain in enumerate(('1/6','1/12','1/12')):
            p.select_option('#groups',str(j))
            assert gain in p.locator('#demoOut').inner_text()
        p.click('[data-tab="judging"]')
        for t,val in [('1','70.23%'),('0','28.06%')]:
            p.click('[data-j="'+t+'"]')
            assert p.locator('#judgeGraph .num').first.inner_text()==val
        for i,u in [(2,'per_vote'),(1,'per_key')]:
            p.select_option('#vote',str(i))
            for tr,n in zip(p.locator('#judgeBody tr').all(),('one_random','ties_only','random_cancel','predict_gain','all_conservative')):
                assert tr.locator('td').last.inner_text()==f"{100*q[n][u]:.3f}%"
        verify('judging')
        p.screenshot(path='tmp/b-'+name+'.png',full_page=True)
        p.click('[data-tab="stream"]')
        for key in ('en_us','hi_in','te_in','all'):
            p.select_option('#lang',key)
            ref=(s['by_silence_ms']['500'] if key=='all' else s['primary_language'][key])['policies']
            for row,k in zip(p.locator('#streamBody tr').all(),('deadline','matching','water','offline')):
                for t,attr in zip(row.locator('td').all_inner_texts()[1:],('early','late','erasures','mean_final_delay_ms')):
                    assert abs(float(t.replace(',',''))-ref[k][attr])<=.00501
        verify('stream')
        p.screenshot(path='tmp/c-'+name+'.png',full_page=True)
        p.click('[data-tab="evidence"]')
        verify('evidence')
        p.close()
        print('PASS',name, '21 rank comparisons, 3 pairings, 2x2 judge views, 4 language views')
    b.close()
