"""Plot exact finite witnesses and proved envelopes, not empirical data."""
from pathlib import Path
import importlib.util
import json

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np
from scipy.optimize import brentq

ROOT = Path(__file__).parent
spec = importlib.util.spec_from_file_location('locality', ROOT/'agent-locality/check_locality.py')
locality = importlib.util.module_from_spec(spec)
import sys
sys.dont_write_bytecode = True
sys.modules[spec.name] = locality
spec.loader.exec_module(locality)
mp.mp.dps = 70

plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
    'axes.titlesize':12,'axes.labelsize':10,'svg.fonttype':'none',
    'axes.spines.top':False,'axes.spines.right':False})
fig, axs = plt.subplots(1,3,figsize=(15.4,4.7),layout='constrained')
fig.patch.set_facecolor('#f8fafc')
colors = dict(witness='#2563eb',upper='#d97706',classical='#0f766e',guide='#64748b')
for ax in axs:
    ax.set_facecolor('#ffffff')
    ax.grid(True,which='major',color='#dbe3eb',linewidth=.65)
    ax.set_axisbelow(True)

# A: growing dimensions, x=1. The bath gap varies with the dimension.
ms = np.unique(np.logspace(2,12,100).astype(np.int64))
ratios, upper = [], []
for m in ms:
    mm = mp.mpf(int(m)); E=mp.root(mm,3)
    ratios.append(float(locality.formulas(mm,0,1,E)['ratio']))
    d=int(m)+1
    chi=d*d/(4*(d-1))
    K=chi*np.exp(2)
    upper.append(brentq(lambda z:z**3-z-K,1,1+np.cbrt(K)+1e-8))
axs[0].loglog(ms+1,ratios,color=colors['witness'],lw=2.2,label='Exact bath construction')
axs[0].loglog(ms+1,upper,color=colors['upper'],lw=1.8,label='Proved cubic upper bound')
axs[0].loglog(ms+1,np.cbrt(ms)/3,color=colors['guide'],ls='--',lw=1.5,label=r'Leading witness: $d^{1/3}/3$')
axs[0].set_title('A  Cube-root dimension cost',loc='left',fontweight='bold')
axs[0].set_xlabel('Local and bath dimensions (equal)')
axs[0].set_ylabel('Ordinary variance / susceptibility')
axs[0].text(.04,.95,r'Fixed interaction budget $x=1$',transform=axs[0].transAxes,va='top',fontsize=9)
axs[0].legend(loc='lower right',fontsize=8,framealpha=.95)

# B: two qubits, exact norm budget, tuned bath gap.
xs=np.linspace(1,45,120)
rat2=[]
for x in xs:
    xx=mp.mpf(float(x));h=mp.sqrt(4*xx*xx+1)-1;g2=h/2
    E=mp.root(g2*mp.exp(h),3)
    rat2.append(float(locality.formulas(1,h,g2,E)['ratio']))
axs[1].semilogy(xs,rat2,color=colors['witness'],lw=2.2,label='Two-qubit construction')
axs[1].semilogy(xs,1+np.cbrt(xs*xs*np.exp(2*xs)),color=colors['upper'],lw=1.8,label='Proved upper bound')
axs[1].semilogy(xs,xs/np.tanh(xs),color=colors['guide'],ls='--',lw=1.6,label='Isolated-system ceiling')
axs[1].set_title('B  A bath changes the scaling',loc='left',fontweight='bold')
axs[1].set_xlabel(r'Interaction budget $x=\beta\|U\|$')
axs[1].set_ylabel('Ordinary variance / susceptibility')
axs[1].text(.04,.95,'Both local and bath dimensions = 2',transform=axs[1].transAxes,va='top',fontsize=9)
axs[1].legend(loc='lower right',fontsize=8,framealpha=.95)

# C: binary capacity approaching zero. Exact quantum formula versus a
# universal classical upper bound; not a plot of the exact classical max.
Cs=np.logspace(-1,-10,100)
Q=[]
for C in Cs:
    cc=mp.mpf(float(C));lo=mp.mpf(0);hi=mp.mpf('.5')
    for _ in range(260):
        z=(lo+hi)/2
        hz=-z*mp.log(z)-(1-z)*mp.log(1-z)
        if hz<cc:lo=z
        else:hi=z
    z=(lo+hi)/2
    Q.append(float(1/z+1/(1-z)))
k=float(mp.exp(3)-3*mp.e+2)
axs[2].loglog(Cs,Q,color=colors['witness'],lw=2.2,label='Exact quantum envelope')
axs[2].loglog(Cs,1+k*Cs,color=colors['classical'],lw=2.2,label='Classical upper bound')
axs[2].axhline(1,color=colors['guide'],ls='--',lw=1)
axs[2].invert_xaxis()
axs[2].set_title('C  Binary moment separation',loc='left',fontweight='bold')
axs[2].set_xlabel('Capacity in nats, approaching zero')
axs[2].set_ylabel('Petz moment envelope (order 3)')
axs[2].text(.04,.95,'Quantum output dimension = 2\nClassical input alphabet = 2',transform=axs[2].transAxes,va='top',fontsize=9)
axs[2].legend(loc='center right',fontsize=8,framealpha=.95)

fig.suptitle('Sharp resource laws: rare local outcomes, bath support, and moment tails',
             fontsize=16,fontweight='bold',x=.012,ha='left')
fig.savefig(ROOT/'round2_overview.png',dpi=180)
fig.savefig(ROOT/'round2_overview.svg')
svg_path = ROOT/'round2_overview.svg'
svg_path.write_text('\n'.join(line.rstrip() for line in svg_path.read_text().splitlines())+'\n')
(ROOT/'plot_values.json').write_text(json.dumps({
    'scope':'Exact finite-family formulas and proved upper envelopes, not measured data.',
    'dimension':{'m':ms.tolist(),'witness_ratio':ratios,'upper_bound':upper},
    'interaction':{'x':xs.tolist(),'witness_ratio':rat2},
    'binary':{'capacity':Cs.tolist(),'quantum':Q,'classical_upper':(1+k*Cs).tolist()}
},indent=2)+'\n')
print('Saved round2_overview.png, round2_overview.svg, and plot_values.json')
