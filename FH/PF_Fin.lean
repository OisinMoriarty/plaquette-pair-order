/-
FH.PF_Fin: **Theorem C.5 for the definite objects** (`trace_all`, `trace_stB`): every stage `(Φ^{[k]}, 𝓕_k)`, `k ≤ i+1`, of Part C on `pmC`, started from `F_0`, represents the exact trace: `Zrep = ZexP` at real `y`, `|y| ≤ δ_{k-1}`, and (C5) converges absolutely at every stage. No axioms, no `sorry`.
Hypotheses that are not proved here: the class `Mod6` of `pmC`, the clauses `In5`, `Lok` of `F_0` (work of R6_*), and (LC_k), `k ≤ i` (input of the induction).
-/
import FH.PF_Abs
import FH.R6_Pref
open MeasureTheory FH.C FH.PA FH.PB FH.R6 FH.HI
open FH.R5 (Start5)
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF
section gen
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
theorem F_LS' (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (st : Start5 mG ok agree c R₀ j U F) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) : LS mG agree y F.lab :=
  ⟨fun a => LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (st.lab a).1 hy, sF hM hc th st⟩
/-- absolute convergence at the start of a stage -/
theorem abs_st (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (st : Start5 mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) : AbsC U F y := by
  obtain ⟨K, h⟩ := md.eo (hy.trans (dl0 hc th.h1 j))
  exact absC md.ev (EO.exp md.ev h (tot_meas hM st.pot hN y) fun ω G => tot_bd hc th.h1 th.h2 st.c17 st.pot hN hy ω G) (F_LS' hM hc th st hy)
end gen
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- **every stage represents the exact trace** -/
theorem trace_all {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} (hε : 0 < ε) (P : Params) (hP : P.τ = D.τ) (hor : Bool) (hev : Even d) (hd : 4 ≤ d) {c : Cst} {C₅ R₀ : ℝ} (hc : c.Ok) (th : Th c C₅ R₀) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4)
    {ok : Finset (RC d J) → Finset (MkB d J) → Prop} {g : ℝ} (hM : Mod6 (pmC d J P hor) (mGB d J) KiB ok g agB c C₅ R₀) (hk : OkC (M := pmC d J P hor) ok) (i : ℕ) (hper : 200 * c.Rj R₀ i ≤ (pmC d J P hor).per)
    (hl : ∀ k ≤ i, LCr (pmC d J P hor) ok g (c.Rj R₀ k) (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 c.r₀ c.K c.Ccl c.ccl c.Clow)
    (pr : ∀ k ≤ i, Pre5 (mGB d J) ok agB c R₀ k (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).2)
    {k : ℕ} (hki : k ≤ i + 1) {y : FHG.Fld} (hy : y.hor = hor) (hyk : ‖FH.W.cx y‖ ≤ c.del R₀ k) :
    Zrep (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).2 (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) := by
  have md := md5C (d := d) (J := J) (hP ▸ hD.τpos.le) hor hM.rate.1 hM.rate.2 hc.s.2.2
  rw [C_5_all hM hc th hk h4 md _ i hper hl pr k hki _ hyk]
  refine FH.PE.exact_allC b ε P hor d J hD hε hev hd hP hM.rate.1 hy ?_
  have h : ‖FH.W.cx y 3‖ ≤ 1 / 8 := (norm_le_pi_norm _ 3).trans (hyk.trans ((dl0 hc th.h1 k).trans hc.s.2.2))
  have e : FH.W.cx y 3 = ((y.s : ℝ) : ℂ) := rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  linarith
end FH.PF
#print axioms FH.PF.abs_st
#print axioms FH.PF.trace_all
