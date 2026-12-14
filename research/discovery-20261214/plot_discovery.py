"""Render the continuation's quantitative comparisons from recorded diagnostics."""

import json
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq

ROOT=Path(__file__).resolve().parent
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
    'axes.spines.top':False,'axes.spines.right':False,
    'axes.titleweight':'bold','axes.labelcolor':'#253347',
    'text.color':'#253347','xtick.color':'#536174','ytick.color':'#536174',
    'axes.edgecolor':'#bdc5cc','grid.color':'#e5e9ec','axes.axisbelow':True})
navy,teal,orange,grey='#253f68','#14857f','#c46c35','#8a959f'

frontier=json.loads((ROOT/'agent-frontier/frontier_decomposition_diagnostics.json').read_text())
dim=json.loads((ROOT/'dimension_cost_results.json').read_text())
mech=json.loads((ROOT/'agent-mechanism/mechanism_checks.json').read_text())

fig,axes=plt.subplots(2,2,figsize=(12.6,8.4),layout='constrained')
fig.suptitle('Information fluctuations: four consequences of resource constraints',fontsize=17,fontweight='bold')

ax=axes[0,0]
rows=[x for x in frontier['asymptotic_witnesses'] if float(x['Delta'])==2]
B=np.array([float(x['B']) for x in rows])
ax.plot(B,[float(x['block_gap_over_predicted_leading_gap']) for x in rows],'-o',color=navy,label='Exceptional-block witness',markersize=4)
ax.plot(B,[float(x['qubit_gap_over_predicted_leading_gap']) for x in rows],'--s',color=teal,label='Normalized qubit witness',markersize=4)
ax.axhline(1,color=grey,linewidth=1,linestyle=':',label='Proved limiting value')
ax.set(title='A. The exponential correction is realized',xlabel='Background log-spectral width B',
       ylabel='Deficit from B + Δ / predicted leading deficit',ylim=(.90,1.008))
ax.text(.04,.08,'Δ = 2; leading deficit = 2B √g(2) exp(−B/2)',transform=ax.transAxes,fontsize=9)
ax.legend(loc='lower right',bbox_to_anchor=(1,.18),frameon=False,fontsize=8)
ax.grid(True,alpha=.7)

ax=axes[0,1]
case=dim['cases'][0]
d=np.array([x['d'] for x in case['rows']])
ax.semilogx(d,[x['d_times_gap'] for x in case['rows']],'-o',color=navy,markersize=4,label='Actual normalized dilution family')
co=case['straddling_unscaled_asymptotic_coefficient']
ax.axhline(co,color=orange,linestyle='--',linewidth=1.5,label=f'Written expansion: {co:.6f}')
ax.set(title='B. Approaching a block value costs dimension',xlabel='Total Hilbert-space dimension d',
       ylabel='d × (block quotient − normalized V/D)')
ax.text(.30,.91,'B = 4, Δ = 2; selected stationary block',transform=ax.transAxes,fontsize=9)
ax.legend(loc='upper right',bbox_to_anchor=(1,.84),frameon=False,fontsize=8)
ax.grid(True,alpha=.7)

ax=axes[1,0]
chain=mech['chain_cases']
ns=np.array([x['n_spins'] for x in chain])
def kap(x): return x*x/(x-1+np.exp(-x))
global_bound=[min(kap(x['B']+x['Delta']),kap(x['Delta'])*x['B']/(2*np.tanh(x['B']/2))) for x in chain]
ax.plot(ns,global_bound,'--o',color=grey,markersize=4,label='Existing global-width coefficient')
ax.plot(ns,[x['local_coefficient'] for x in chain],'-',color=orange,label='Derived local coefficient')
ax.plot(ns,[x['variance_to_information'] for x in chain],'-o',color=teal,markersize=4,label='Actual Gibbs-state V/D')
ax.set(title='C. A local perturbation has a local bound',xlabel='Number of spins in the interacting chain',ylabel='Variance / information, or its upper coefficient')
ax.set_xticks(ns)
ax.legend(loc='upper left',frameon=False,fontsize=8)
ax.grid(True,alpha=.7)

ax=axes[1,1]
delta=np.geomspace(.1,1e-8,120)
qs=[]
for dd in delta:
    eps=brentq(lambda p:-p*np.log(p)-(1-p)*np.log1p(-p)-p*np.log(2)-dd,
               1e-18,1/3,xtol=1e-24)
    Q=1/eps+4/(1-eps)
    classical_upper=3/(-np.expm1(-dd))
    qs.append(Q/classical_upper)
ax.semilogx(delta,qs,color=navy,linewidth=2)
ax.axhline(1,color=grey,linestyle=':',linewidth=1)
ax.set(title='D. A separation at fixed output dimension',xlabel='Excess capacity δ above log 2, approaching zero →',
       ylabel='Quantum maximum / classical upper bound',xlim=(.1,1e-8))
ax.text(.04,.92,'d = 3, moment shift t = 2 (Petz order 3)',transform=ax.transAxes,fontsize=9)
ax.text(.04,.82,'The true quantum/classical ratio is at least this large.',transform=ax.transAxes,fontsize=8)
ax.grid(True,alpha=.7)

fig.get_layout_engine().set(rect=(0,.04,1,.95),h_pad=.12,w_pad=.12)
fig.text(.015,.012,'Written results with internal AI review; existing reduction remains a written proof. Numerical witnesses are diagnostics, not global optimization certificates.',fontsize=8,color='#657082')
for extension in ['png','svg']:
    path=ROOT/f'discovery_overview.{extension}'
    fig.savefig(path,dpi=180,facecolor='white')
    print(path)
