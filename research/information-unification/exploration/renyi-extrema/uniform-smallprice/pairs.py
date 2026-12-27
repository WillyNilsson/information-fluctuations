"""Generate the signed pair test from the nonnegative case."""
from pathlib import Path

src = Path("../uniform-ordinary/low.cpp").read_text()


def change(old, new, count=1):
    global src
    if src.count(old) != count:
        raise ValueError(f"Unexpected source while replacing {old!r}")
    src = src.replace(old, new)


change('// Small positive prices in the ordinary cone. See low.md.\n'
       '// Based on ../uniform-cone/weak.cpp with a fixed shift 1/40.',
       '// Generated signed small price test. See smallprice.md.')
change('q(8,100)', 'q(218,1000)', 2)
change('q(1,40)', 'q(28,1000)', 2)
change('I press(I){return rr;}', 'I press(I){return rr+q(1,100);}')
change('mgrid[cj].slope*h;', 'mgrid[cj].slope*h+q(1,100);')
change('I zcap=lows(m.r,-1).z;', 'I zcap=1-deflow(m.r,q(171,100));')
change('I Bmax=I(m.r)/zcap-zcap;', 'I Bmax=I(m.r)/zcap+q(29,100)-zcap;')
change('0.399,.5,1', 'q(53,100).l,.75,1')
change('q(25,100),1,0', 'q(38,100),1,0')
change('q(4,10)*rr', 'q(8,100)*rr')
change('return idx<121?q(16,100):q(14,100);', 'return idx<150?q(16,100):q(153,1000);')
change('I r=x/X;', 'if(idx<=2)return 0;\n    I r=x/X;')
change('B=b+rr;', '''B=b+rr;
    if(idx>=120){
        I n=k+1;
        require(((n-1/n)/ln(n)-2-b).l>q(4,100).r,"additional gap");
        B=B+q(4,100);
    }''')
change('PASS small ordinary price pair checks', 'PASS signed small price pair checks')
if __name__ == "__main__":
    print(src)
