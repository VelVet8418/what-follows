"""Compare 891 three-year spans with the independent Python implementation."""
from pathlib import Path
import subprocess
import json
import runpy

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT/'tourism'/'calendar'


def main():
    # The two alignments share February through December. We test both anyway.
    program = """
    global.window={};
    const tool=require('./seasoncalc.js');
    require('./assets/atlas.js');
    const places=tool.cohorts(window.ATLAS);
    for(const align of ['start','end'])for(const r of ['top2','adjacent2']){
      console.log(JSON.stringify(tool.compare(places,r,align)));
      for(const place of places)console.log(JSON.stringify(tool.exportView(place,r,align)));
    }
    """
    engine = runpy.run_path(str(BASE/'windows.py'))
    source = ROOT/'tourism'/'eu27.csv'
    codes = {geo for geo, year in engine['source'](source)}
    coverage, summary, rows = engine['analyze'](source, codes)
    stock = {(geo,rule,group,a):rest for geo,rule,group,a,*rest in rows[1:]}
    assert len(stock) == len(rows)-1
    output = subprocess.Popen(['node','-e',program], cwd=ROOT/'docs', stdout=subprocess.PIPE, encoding='utf8')
    lines=output.stdout
    count=0
    for align in ('start','end'):
        for rule in ('top2','adjacent2'):
            data = json.loads(next(lines))
            totals = coverage[align][rule]
            assert data['unanimous']==totals['all_starts_same']['joint']
            assert data['steadyTotal']==totals['all_starts_same']['TOTAL']
            assert data['any']==totals['reversals_any'] and data['always']==totals['reversals_every']
            selected = [r for r in summary if r[0:2]==[align,rule]]
            assert len(selected)==len(data['starts'])==12
            for a, b in zip(selected, data['starts']):
                assert [a[4],a[5],a[6],a[7],a[10]]==[b['down'],len(b['reverse']),b['retained'],b['total'],b['all']]
            seen=set()
            for i in range(coverage[align]['aligned']):
                entry=json.loads(next(lines))
                geo=entry['geo']
                y=entry['january_reference_years'][0]
                assert (geo,y) not in seen and entry['alignment']==align and entry['rule']==rule
                seen.add((geo,y))
                assert len(entry['comparisons'])==12
                for k, item in enumerate(entry['comparisons'],1):
                    assert item['first_month']==k and len(item['series'])==3
                    for group, record in zip(('TOTAL','DOM','FOR'),item['series']):
                        a,b=record['first'],record['second']
                        base=y if k==1 or align=='start' else y-1
                        assert a['from']==f'{base}-{k:02d}'
                        key=geo,rule,group,a['from']
                        got=[*a['peak_months'],a['peak_nights'],a['nights'],b['from'],
                             *b['peak_months'],b['peak_nights'],b['nights'],record['sign']]
                        assert got==stock[key][:-1],(key,got,stock[key])
                        assert abs(float(stock[key][-1])-record['delta_pp'])<=0.0000000051,key
                        count+=1
    assert not lines.read() and output.wait()==0
    print(f'{count:,} group comparisons agree on peak dates, counts, denominators and changes.')


if __name__=='__main__':
    main()
