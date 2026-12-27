"""Fixed constant enclosures for tail.md using the same outward arithmetic."""
from verify import I, prove, a, q, b, er, d, hp, wp

prove("erasure mass parameter", er, ".505", ".506")
prove("d", d, "4.78", "4.80")
prove("hp", hp, ".96", "1")
prove("wp", wp, "1.20", "1.21")
prove("rho100", (a/q)**100, ".22", ".224")
prove("rho150", (a/q)**150, ".10", ".106")
prove("power151", (1-b)**151, ".62", ".64")
prove("curvature coefficient", I("1.01")*I("-.99").exp(), ".37", ".38")
z = I(".5")
dh=z*(z/b).ln()-z+b
dg=(1-z)*((1-z)/(1-b)).ln()+z-b
rg=(1-b)*dh/d-dg
prove("Rg at half", rg, ".27", ".29")
prove("Rg/Dh at half", rg/dh, ".133", ".135")
prove("derivative bound", (1-b)*(-b.ln())/d, "1.20", "1.21")
prove("K/t lower estimate", (I(".988")-I(".011")-I(".003")-I(".224")*(I("1.012")+1/I("4.78")))/I("1.21"), ".57", ".59")
