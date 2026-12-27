"""更新本书定理形式化清单：按章清单为准，重算按章统计表，并重新生成按类别清单。
用法：python3 工具/更新清单.py  [编号|名称|类别|所在文件|说明  ...]（每个参数更新一行，名称用于区分无标签条目）"""
import re,sys,collections
P='本书定理形式化清单.md'; Q='本书定理形式化清单-按类别.md'
s=open(P,encoding='utf-8').read(); L=s.split('\n')
upd=[a.split('|') for a in sys.argv[1:]]
rows=[]
for i,l in enumerate(L):
    if re.match(r'^\| (定理|引理|推论|命题)',l):
        c=[x.strip() for x in l.strip('|').split('|')]
        for u in upd:
            if c[0]==u[0] and c[1]==u[1]:
                c=u[:]; u.append('used')
        L[i]='| '+' | '.join(c[:5])+' |'; rows.append(c[:5])
for u in upd: assert u[-1]=='used', u
def chap(num):
    m=re.search(r'第 (\d+) 章|附录 ([A-I])|^\S+ (\d+)\.|^\S+ ([A-I])\.',num)
    if m.group(1) or m.group(3): return '第 %d 章'%int(m.group(1) or m.group(3))
    return '附录 '+(m.group(2) or m.group(4))
s='\n'.join(L)
cnt=collections.Counter(r[2] for r in rows)
for k in ['A','A′','B','C']:
    s=re.sub(r'(\n\| %s \| [^|\n]+\| )\d+( \|)'%re.escape(k), lambda m:m.group(1)+str(cnt[k])+m.group(2), s, count=1)
st=collections.OrderedDict()
for c in rows:
    d=st.setdefault(chap(c[0]),collections.Counter()); d['n']+=1
    if '已完成' in c[4]: d['done']+=1
    else: d[c[2]]+=1
    if '已写入' in c[4]: d['part']+=1
T=['| 章 | 条数 | 已完成 | 待做 A | 待做 A′ | B | C |','|---|---|---|---|---|---|---|']; tot=collections.Counter()
for k,v in st.items():
    T.append(f"| {k} | {v['n']} | {v['done']} | {v['A']} | {v['A′']}{'（其中 %d 条部分完成）'%v['part'] if v['part'] else ''} | {v['B']} | {v['C']} |"); tot.update(v)
T.append(f"| **合计** | **{tot['n']}** | **{tot['done']}** | **{tot['A']}** | **{tot['A′']}** | **{tot['B']}** | **{tot['C']}** |")
s=re.sub(r'\| 章 \| 条数 \|.*?\| \*\*合计\*\*[^\n]*','\n'.join(T),s,flags=re.S)
open(P,'w',encoding='utf-8').write(s)
# 按类别清单：保留其开头说明、各类说明与末尾的调整表，只重写表格行
q=open(Q,encoding='utf-8').read()
done=collections.Counter(r[2] for r in rows if '已完成' in r[4])
for k in ['A','A′','B','C']:
    q=re.sub(r'(\n\| %s \| [^|\n]+\| )\d+ \| \d+ \|'%re.escape(k), lambda m:m.group(1)+f'{cnt[k]} | {done[k]} |', q, count=1)
q=re.sub(r'\| 合计 \| \| \d+ \| \d+ \|',f'| 合计 | | {len(rows)} | {sum(done.values())} |',q)
def stt(c): return '✅ 已完成' if '已完成' in c[4] else ('◐ 部分完成' if '已写入' in c[4] else '待做')
def cl(t): return t.replace('；**已完成**','').replace('**已完成**','').strip() or '—'
parts=re.split(r'(\n## [一二三四]、[^\n]*（(?:A|A′|B|C) 类）\n)',q)
out=parts[0]
for j in range(1,len(parts),2):
    h=parts[j]; k=re.search(r'（(A|A′|B|C) 类）',h).group(1); body=parts[j+1]
    pre,_,rest=body.partition('| 编号 |')
    tail=rest[rest.find('\n\n'):] if '\n\n' in rest else '\n'
    tbl='| 编号 | 名称 | 状态 | 所在文件 | 说明 |\n|---|---|---|---|---|\n'+'\n'.join(f'| {c[0]} | {c[1]} | {stt(c)} | {c[3]} | {cl(c[4])} |' for c in rows if c[2]==k)
    out+=h+pre+tbl+tail
open(Q,'w',encoding='utf-8').write(out)
print('类别',dict(cnt),'已完成',dict(done))
