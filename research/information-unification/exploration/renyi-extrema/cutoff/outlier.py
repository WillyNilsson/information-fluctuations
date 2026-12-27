"""Directed rational checks for the one-outlier transfer estimate."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import Q, require, lo, hi

k = 424
a, beta = Q('.000365'), Q('.00018')
u = Q('.155')
v = 1-u
require(k*a<u and k*a*hi(550)<1)
require(a*(550*lo(550)-549)>1)
require(a*(450*hi(450)-449)<v)
require(447/hi(450)>70)
require(v*v/6-Q('.66')*Q('3.15')*u*v/9-k*beta>Q('.012'))
require(2*v*v/9-2*u*v/9-k*beta>Q('.012'))
require(2*v*(v-u/Q('.6'))/9>Q('.11'))
require(Q('.01')*v*v*70>Q('.49'))
require(min(Q('.11'),beta*449-2/(9*Q('.99')*70))-(k-1)*beta>Q('.001'))
print('PASS: outlier contacts and both price margins for 1 to 424 retained columns.')
