# Modelling choices and conventions
**These notes concern intermediate definitions.** The final theorem has no hypotheses, and its statement uses none of the choices below. The list is not complete; see also the comments marked MODEL in the sources.

Written for the definitions of Parts B to D and extended by the docstrings marked MODEL in the sources.

**What a compiled file here means.** Definitions and statements type-check, and the theorems follow from the hypotheses written in their statements. A named assumption is a hypothesis, never an `axiom`. A compiled statement is not evidence that the statement is true.

## Choices
1. Words are total functions `ℤ×ℤ → Letter`; only letters on the region are read.
2. A bond is oriented (right or up), so each bond is one event label and is counted once.
3. Kernels are values in `[0,∞]`: sum over n and event labels, Lebesgue integral over strictly ordered times. No convergence is presupposed. `logZ` takes values in `EReal`; the log of a zero kernel is `⊥`.
4. The slope factor is `exp(τ μ ∫ count dt)` along the actual path. The potential enters as `exp Φ(history)`.
5. The pressure `p` is a datum in `Params`. That it is the pressure of the model is a named hypothesis of the lemmas that need it, and is proved before the final theorem uses them.
6. `H, H_act : ℝ≥0∞`. Statements must say `H ≠ 0`. `H^{-p₁}` is `0` at `⊤`.
7. A tile is (face, level, two indices). Spatial planes are defined by the rounding rule of B.D1, time planes by exact halving. Tiles are half open.
8. Test 6: initial segments are `{t < θ}`, final segments `{θ ≤ t}`, for every real θ.
9. Added actions are not in the clock list, are in fluxes, `K_P`, segments and the net count.
10. "In the elementary cell over the tile" is encoded by the orthogonal foot.
11. The outside history is a global history that also shows the end words at the faces; inner actions are inserted into it.
12. Fluxes on temporal tiles use the number of sites of the tile, `|P|_act`.
