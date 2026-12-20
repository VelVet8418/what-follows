'use strict';
const data=window.APPLE;
const columns=en?data.segments:['美洲','欧洲','大中华区','日本','亚太其他地区'];
const products=en?['iPhone','Mac','iPad','Wearables etc.','Services']:['iPhone','Mac','iPad','可穿戴等','服务'];
let year='2025',world='unchanged';
function display(){
  const names=data.examples[world];
  const before=data.synthetic_tables[names[0]],after=data.synthetic_tables[names[1]];
  const cells=year==='2024'?before:after;
  const actual=data.annual[year];
  const total=rows=>rows.reduce((sum,v)=>sum+v,0);
  if(!cells.every((row,i)=>total(row)===actual.products[i])||!columns.every((_,j)=>total(cells.map(row=>row[j]))===actual.segments[j]))throw Error('Inconsistent margins');
  $$('[data-world]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.world===world));
  $$('[data-year]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.year===year));
  const tbl=$('#accounts');tbl.replaceChildren();
  function row(columns,i){
    const tr=document.createElement('tr');
    columns.forEach((v,j)=>{
      const h=(!j||!i)?'th':'td',el=textNode(h,v);
      if(i===1&&j===3)el.className='target';
      else if(year==='2025'&&((i===1&&j===1)||(i===4&&(j===1||j===3))))el.className='other';
      if(i===6||j===6)el.className='total';
      tr.append(el);
    });
    tbl.append(tr);
  }
  row([t('假设表 ','Illustration · ')+year,...columns,t('实际合计','Reported')],0);
  cells.forEach((r,i)=>row([products[i],...r.map(num),num(actual.products[i])],i+1));
  row([t('实际合计','Reported'),...actual.segments.map(num),num(actual.total)],6);
  const x=before[0][2], y=after[0][2];
  $('#claim').textContent=t('大中华区 iPhone 假设值　','Hypothetical iPhone, Greater China　')+num(x)+' → '+num(y)+'　('+(y>x?'+':'')+num(y-x)+')';
  $('#matrixnote').textContent=t('单位为百万美元。金色为目标格，青色为同步调整的三格。所有内部格均为虚构。','USD millions. Gold marks the target, teal marks the three offsets in FY2025. All interior cells are invented.');
}
$$('[data-year]').forEach(b=>b.onclick=()=>{year=b.dataset.year;display()});
$$('[data-world]').forEach(b=>b.onclick=()=>{world=b.dataset.world;year='2025';display()});
display();
