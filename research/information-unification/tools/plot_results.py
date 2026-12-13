"""Generate the explanatory figure from analytic formulas.

Requires matplotlib 3.10.8 and numpy. This optional figure generator is not
part of the mathematical proof or the numerical diagnostic gate.
"""

from pathlib import Path
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

root = Path(__file__).resolve().parents[1]
b = np.geomspace(2, 1000, 500)
r = np.tanh(b / 2)
s = 1 / b
d = r / b
v = 1 - d * d
w = (1 - r * r) * s * s + 2 * r / b * (1 - s * s)
alphabet = np.geomspace(3, 4096, 500)
c = math.log(2)
upper = 1 + c * (alphabet - 1) ** 2 / (alphabet * np.log(alphabet) - alphabet + 1)
erasure = 1 + c * (alphabet - 2) / np.log(alphabet - 1)

plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False})
fig, ax = plt.subplots(1, 2, figsize=(12.3, 4.5), constrained_layout=True)
ax[0].semilogx(b, v, color="#7b2cbf", lw=2.7, label="Ordinary information variance V")
ax[0].semilogx(b, w, color="#1d7874", lw=2.5, label="Canonical variance W")
ax[0].semilogx(b, d, color="#d56f16", lw=2.5, label="Mean information D")
ax[0].set(xlabel="Background spectral width B", ylabel="D in nats; V and W in nats²",
          title="Fixed physical contrast: different limits", ylim=(0, 1.07))
ax[0].legend(loc="center right", frameon=False, fontsize=9.7)
ax[0].text(0.03, .04, "Two-level states; contrast = 2", transform=ax[0].transAxes, color="#4b5563")
ax[0].grid(alpha=.16)
ax[1].loglog(alphabet, alphabet, color="#7b2cbf", lw=2.7, label="Quantum construction: M₁ = d")
ax[1].loglog(alphabet, upper, color="#1d7874", lw=2.5, label="Classical upper bound")
ax[1].loglog(alphabet, erasure, color="#1d7874", lw=1.5, ls="--", label="Classical erasure example")
ax[1].fill_between(alphabet, upper, alphabet, color="#7b2cbf", alpha=.07)
ax[1].set(xlabel="Classical alphabet / quantum dimension d", ylabel="Likelihood moment M₁",
          title="Same one-bit capacity: different moment limits")
ax[1].legend(loc="upper left", frameon=False, fontsize=9.6)
ax[1].grid(alpha=.16)
out = root / "figures"
out.mkdir(exist_ok=True)
fig.savefig(out / "information_resources.png", dpi=180)
fig.savefig(out / "information_resources.svg")
svg = out / "information_resources.svg"
svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
print(out / "information_resources.png")
