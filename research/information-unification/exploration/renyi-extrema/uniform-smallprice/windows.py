"""Generate one of three close-multiplier comparisons from pairs.py."""
import sys
import pairs

table = {
    # R, delta ceiling, minimum retained offset, h upper,
    # price floor, regular and weak pressure increments (thousandths).
    "A": (35, 248, 525, 290, 400, 5, 5),
    "B": (40, 230, 600, 450, 400, 12, 21),
    "C": (42, 140, 700, 580, 350, 20, 40),
}
R, delta, floor, hi, price, reg, weak = table[sys.argv[1]]
sub = pairs.change
sub("q(218,1000)", f"q({delta},1000)", 2)
sub("q(28,1000)", f"q({R},1000)", 2)
sub("I press(I){return rr+q(1,100);}", f"I press(I){{return rr+q({reg},1000);}}")
sub("mgrid[cj].slope*h+q(1,100);", f"mgrid[cj].slope*h+q({weak},1000);")
sub("q(171,100)", f"q({2000-hi},1000)")
sub("q(29,100)", f"q({hi},1000)")
sub("q(53,100).l,.75,1", f"q({floor},1000).l,.75,1")
sub("q(38,100),1,0", f"q({price},1000),1,0")
sub("if(idx<=2)return 0;", "if(idx<=4)return 0;")
sub("PASS signed small price pair checks", "PASS close multipliers, group "+sys.argv[1])
print(pairs.src)
