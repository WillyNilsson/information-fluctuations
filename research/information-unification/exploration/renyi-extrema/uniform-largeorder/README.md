# High-order binary lower envelope

[The proof](lower.md) is a written analytic argument for all real orders at least 33 on the terminal part of the curve. Its last section gives an implication from the corresponding lower-order test to the rest of the curve. The shortcut through uniform-prior channels alone would miss a required inequality. The proof uses the equal row divergences to treat every capacity-achieving prior.

From the package root, run

~~~sh
python3 -B uniform-largeorder/constants.py
~~~

[The checker](constants.py) verifies 52 rational scalar estimates, with elementary exponential enclosures for the logarithmic constants. [The transcript](constants.log) records the result. The algebra, derivative tests, and dimension-free integral estimates are in the written argument. This is separate from the Lean support reductions.

[Contact monotonicity and the posterior change of variables](interface.md) give two independent checks on the companion calculation at lower orders. [Further consequences](consequences.md) give an explicit stability bound on the terminal segment, characterize all equality weights, and identify a sharp class of functions minimized by the symmetric channel. The stated smaller-order implication is conditional on its companion comparison.
