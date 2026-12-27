"""Generate the signed retained comparison. See anchor.md."""
from pathlib import Path

src = Path("../uniform-ordinary/low.cpp").read_text()


def change(old, new, count=1):
    global src
    if src.count(old) != count:
        raise ValueError(f"Unexpected source while replacing {old!r}")
    src = src.replace(old, new)


change('// Small positive prices in the ordinary cone. See low.md.\n'
       '// Based on ../uniform-cone/weak.cpp with a fixed shift 1/40.',
       '// Generated signed pressure test. See anchor.md.\n#include "slabs.hpp"')
change('I rr,capZ,B,CC;', '''I rr,capZ,B,CC;
Slab a0;
double HMIN,HMAX;
I pos(I w){return I(max(0.,w.l),max(0.,w.r));}''')
change('I press(I){return rr;}','''I press(I y){
    return rr+q(a0.reg,1000)*pos(1-B/(y+rr+capZ/y));
}''')
change('press(x)', 'press(y)', 3)
change('q(4,10)*rr', 'q(8,100)*rr')
change('if(idx<25)return q(15,100);', 'if(idx<25)return q(13,100);')
change('if(idx<45)return q(16,100);', 'if(idx<45)return q(14,100);')
change('if(idx<60)return q(17,100);', 'if(idx<60)return q(15,100);')
change('return idx<121?q(16,100):q(14,100);',
       'return idx<150?q(16,100):q(153,1000);')
change('I r=x/X;', 'if(idx<=3)return 0;\n    I r=x/X;')
change('B=b+rr;', '''B=b+rr;
    if(idx>=120){
        I n=k+1;
        require(((n-1/n)/ln(n)-2-b).l>q(4,100).r,"additional gap");
        B=B+q(4,100);
    }''')
change('I s=y<=0?I(2):I(y)+2;', 'I s=I(y)+2;')
change('I zcap=lows(m.r,-1).z;', 'I zcap=lows(m.r,-HMAX).z;')
change('I Bmax=I(m.r)/zcap-zcap;', 'I Bmax=I(m.r)/zcap+HMAX-zcap;')
change('Ldata low0=lows(m.l,x.l),p=lows(m.r,0);', '''if(m.l<=1){
            I H=highroot(x.r,m.r),u=lows(m.l,-HMIN).u;
            if(((2+I(x.l))*(H-u-u*ln(H/u))-sq(H-u)).l>0){
                prune=true;return;
            }
        }
        Ldata low0=lows(m.l,x.l),p=lows(m.r,0);''')
change('0.399,.5,1', 'q(a0.y,1000).l,1')
change('q(25,100),1,0', 'q(a0.m,1000),1,0')
change('I Xup,h=q(1,40);', 'I Xup,h=rr;')
change('x.r+h+q(8,100)/I(x.l)', 'x.r+h+capZ/I(x.l)')
change('double weight,top;', 'double weight,top,omega;')
change('mgrid[cj].slope*h;', '''mgrid[cj].slope*h;
          // The z-panel allowances decrease with price.
          int om=j==2?a0.ww:j==1?a0.wz:m.l>=.75?a0.z75:
             m.l>=.5?a0.z50:m.l>=q(35,100).r?a0.z35:
             m.l>=.25?a0.z25:a0.z0;
          omega=q(om,1000).r;''')
change('I v=I(p.top)-B*d;', '''I e=y>1.e6?I(1):pos(1-boundp(y));
        I v=I(p.top)-B*d+p.omega*e;''')
change('rr=q(1,40);', 'rr=q(a0.rr,1000);')
change('capZ=q(8,100);', 'capZ=q(a0.d,1000);')
change('numerator and multiplier use the fixed shift R = 1/40.',
       'numerator and multiplier use the shift of the current slab.')
change('setbuf(stdout,nullptr);', '''require(argc>=2&&atoi(argv[1])>=1&&atoi(argv[1])<=4,"slab");
    int slab=atoi(argv[1]);a0=slabs[slab];
    HMIN=q(a0.a,1000).l;HMAX=q(a0.b,1000).r;
    require(a0.z0>=a0.z25&&a0.z25>=a0.z35&&a0.z35>=a0.z50&&a0.z50>=a0.z75,
        "z order");
    setbuf(stdout,nullptr);''')
change('if(argc==1)for', 'if(argc==2)for')
change('else for(int i=1;i<argc;++i)certify', 'else for(int i=2;i<argc;++i)certify')
change('puts("PASS small ordinary price pair checks");',
       'printf("PASS signed pair checks, slab %d\\n",slab);')
print(src)
