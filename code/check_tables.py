"""Compare the printed tables with the verifier inputs and replay logs."""
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
import re
import ast
if not __debug__: raise ValueError('Keep assertions enabled')
def read(name):
    return (ROOT / name).read_text(encoding='utf-8')
paper=read('paper/main.tex')
signs=re.findall(r'\\texttt\{([0+ -]+)\}',paper)
assert len(signs)==48
pair=read('code/verify_products.py')
for i,name in enumerate('BTYX'):
    s=re.search("^"+name+r"=table\('([0+ -]+)'\)",pair,re.M)[1]
    assert s.split()==signs[i:16:4]
for i,name in enumerate(['Y8','X8','H8','Z8']):
    words=re.search("^"+name+r"=table\('([0+ -]+)'\)",pair,re.M)[1]
    assert words.split()==signs[16+8*i:24+8*i]
print('All 48 sign strings match the verification script.')
rows=paper.replace(',','').replace('$','').splitlines()
cert=read('evidence/periods.txt').splitlines()
assert len(cert)==5
for line in cert:
    assert line.endswith('PASS')
    p,x,y,zero,a,b,c,d,f,g,h=map(int,re.findall(r'-?\d+',line))
    assert zero==0 and [f,g,h]==[-c,b,-a]
    row=rf'{p}&{x}&+{y}\iota&{a}&{b}&{c}&{d}\\'
    assert any(s.startswith(row) for s in rows),row
print('All five generator and period rows match the C++ output.')
logs=read('evidence/products.txt')
cases=re.findall(r'^\$(\d+)\\cdot(\d+)\$&(.+?)\\\\',paper.replace(',',''),re.M)
assert len(cases)==9
for p,r,row in cases:
    k=int(p)*int(r)
    assert list(map(int,row.split('&')))==[k,4*k*k,2*k,k*k]
    s=f'k {k} order {4*k*k} margins {2*k} all {k*k} shifts verified modulo '
    m=re.search(s+r'(\d+)',logs)
    assert m and int(m[1])>8*k*k
print('All nine numerical rows match the exact correlation checks.')
