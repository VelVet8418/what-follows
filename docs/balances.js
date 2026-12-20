/* The reported totals are inputs. No image or location is an input to the model. */
'use strict';
function hotelBalances(data) {
  const sum = values => values.reduce((a,b) => a+b,0);
  function prepare(year) {
    const report=data.reported[year];
    const gaps=report.segment_fees.map((s,j)=>s-report.consolidated[j]);
    const total=report.elimination_deduction;
    const options=[];
    for(let i=0;i<=gaps[2];i++){
      for(let f=0;f<=gaps[0];f++){
        const e=[f,total-f-i,i];
        const a=gaps.map((g,j)=>g-e[j]);
        if(Math.min(...e,...a)<0)continue;
        if(sum(a)!==report.amortization_deduction)throw new Error('Reconciliation '+year);
        options.push({index:options.length+1,elimination:e,amortization:a,gaps});
      }
    }
    return [options,options.filter(r=>!r.amortization[2]),
            options.filter(r=>!r.amortization[2] && !r.elimination[0])];
  }
  function geography(year,id) {
    const report=data.reported[year];
    const us=data.synthetic_us_by_type[year+'_'+id];
    const table=report.consolidated.map((g,j)=>[us[j],g-us[j],g]);
    const totals=[...report.geography,report.total];
    if(!totals.every((t,j)=>t===sum(table.map(r=>r[j]))) || Math.min(...table.flat())<0)
      throw new Error('Geographic margins '+year);
    return {table,totals};
  }
  function interval(rows, col) {
    const values=rows.map(row=>row.elimination[col]);
    return [Math.min(...values),Math.max(...values)];
  }
  const past=prepare('2024'), current=prepare('2025');
  const limits=current.map((opts,level)=>[0,1,2].map(col=>{
    const [low,high]=interval(past[level],col), [min,max]=interval(opts,col);
    return [min-high,max-low];
  }));
  const compare={reference:geography('2024','reference')};
  for(const id of ['decrease','tie','increase']) compare[id]=geography('2025',id);
  return {past,current,limits,compare};
}
if(typeof module!=='undefined' && module.exports)module.exports=hotelBalances;
