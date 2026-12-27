"""Produce the signed weak-row rerun from the ordinary comparison."""
from pathlib import Path
src = Path("../uniform-ordinary/low.cpp").read_text()
def change(old, new):
    global src
    assert src.count(old)==1, old
    src = src.replace(old,new)
change('I zcap=lows(m.r,-1).z;', 'I zcap=1-deflow(m.r,q(19,10));')
change('I Bmax=I(m.r)/zcap-zcap;', 'I Bmax=I(m.r)/zcap+q(1,10)-zcap;')
# Two-regular and ray checks are unchanged and reused.
start = src.index('    tails(nodes);')
end = src.index('\n}',start)
src = src[:start] + '''    weaktest(nodes);
    printf("%d %lld %zu %lld %lld\\n",idx,mixed,pjm.size(),weakpair,trials);''' + src[end:]
change("for(int n=1;n<=422;n++)certify(n);","{for(int n=1;n<=422;n++)if(n<=6||n>=73)certify(n);}")
change("k regular peaks rays mixed peaks weak price_checks regular_margin","k mixed peaks weak price_checks")
change("PASS small ordinary price pair checks","PASS small signed weak rerun")
print(src)
