/* Three complete years supply every pair of two consecutive twelve-month windows.
   Exact signs are computed before any percentage is rounded. */
'use strict';
const SeasonCalc=(()=>{
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const total=xs=>xs.reduce((a,b)=>a+b,0);
  const month=d=>Math.floor(d/12)+'-'+String(d%12+1).padStart(2,'0');
  function cohorts(atlas){
    const eligible=new Set(atlas.pairs.map(([g,y])=>g+'-'+y));
    const result=[];
    for(const [geo,y] of atlas.pairs){
      if(!eligible.has(geo+'-'+(y+1)))continue;
      const p=atlas.places[geo], obs=seq(3).map(i=>p.nights[y+i]);
      const rows=[0,1].map(i=>obs.flatMap(a=>a[i]));
      rows.unshift(rows[0].map((x,i)=>x+rows[1][i]));
      if(rows.some(r=>r.length!==36 || r.some(n=>!Number.isSafeInteger(n)||n<0) ||
        !Number.isSafeInteger(total(r))))throw new Error('Invalid counts in '+geo);
      if(rows.some(r=>seq(25).some(i=>total(r.slice(i,i+12))===0)))continue;
      result.push({id:geo+'-'+y,geo,y,name:p.name,rows});
    }
    return result;
  }
  function peak(row,offset,rule){
    let a=offset,b=a+1;
    if(rule==='top2'){
      if(row[b]>row[a])[a,b]=[b,a];
      for(let i=offset+2;i<offset+12;i++){
        if(row[i]>row[a]){b=a;a=i}
        else if(row[i]>row[b])b=i;
      }
      if(a>b)[a,b]=[b,a];
    }else if(rule==='adjacent2'){
      for(let i=offset+1;i<offset+11;i++)if(row[i]+row[i+1]>row[a]+row[b]){a=i;b=i+1}
    }else throw new Error('Unknown peak rule');
    return {offset,indices:[a,b],nights:row[a]+row[b],denominator:total(row.slice(offset,offset+12))};
  }
  function diff(a,b){
    const top=BigInt(b.nights)*BigInt(a.denominator)-BigInt(a.nights)*BigInt(b.denominator);
    return {a,b,sign:top<0n?-1:top>0n?1:0,pp:Number(100n*top)/(a.denominator*b.denominator)};
  }
  function evaluate(place,rule,align,k){
    if(!['start','end'].includes(align)||!Number.isInteger(k)||k<0||k>11)throw new Error('Invalid window');
    const start=(align==='end' && k===0)?12:k;
    return place.rows.map(row=>diff(peak(row,start,rule),peak(row,start+12,rule)));
  }
  function view(place,rule,align){
    const results=seq(12).map(k=>evaluate(place,rule,align,k));
    const signs=results.map(list=>list.map(o=>o.sign));
    return {results,signs};
  }
  function compare(places,rule,align){
    const starts=seq(12).map(()=>({all:0,total:0,down:0,reverse:[],retained:0}));
    let unanimous=0,any=0,always=0,steadyTotal=0;
    for(const p of places){
      const {signs}=view(p,rule,align);
      let same=0,rev=0,stable=0;
      const flip=([a,b,c])=>a<0&&b>0&&c>0;
      signs.forEach((s,k)=>{
        const stats=starts[k];
        if(s.every((x,i)=>x===signs[0][i])){stats.all++;same++}
        if(s[0]===signs[0][0]){stats.total++;stable++}
        if(s[0]<0)stats.down++;
        if(flip(s)){stats.reverse.push(p.id);rev++;if(flip(signs[0]))stats.retained++}
      });
      if(same===12)unanimous++;
      if(stable===12)steadyTotal++;
      if(rev)any++;
      if(rev===12)always++;
    }
    return {starts,unanimous,steadyTotal,any,always};
  }
  function exportView(place,rule,align){
    const {geo,y,name,rows}=place;
    const window=p=>({from:month(12*y+p.offset),to:month(12*y+p.offset+11),
      peak_months:p.indices.map(i=>month(12*y+i)),peak_nights:p.nights,nights:p.denominator});
    return {source:'Eurostat TOUR_OCC_NIN2M',source_url:'https://doi.org/10.2908/TOUR_OCC_NIN2M',
      retrieved:'2026-12-20',calculation:'What Follows? Year boundaries v1',geo,name,rule,alignment:align,
      january_reference_years:[y+(align==='end'?1:0),y+(align==='end'?2:1)],
      series_order:['TOTAL','DOM','FOR'],monthly:seq(36).map(i=>[month(12*y+i),...rows.map(row=>row[i])]),
      comparisons:view(place,rule,align).results.map((result,k)=>({first_month:k+1,
        series:result.map(d=>({first:window(d.a),second:window(d.b),sign:d.sign,delta_pp:d.pp}))}))};
  }
  return {cohorts,month,evaluate,view,compare,exportView};
})();
if(typeof module!=='undefined' && module.exports)module.exports=SeasonCalc;
