/-
FH.PD_Red: **Lemma A.7 reduced to two statements**, after (a) (`zexp_marked`) and (b) on labels (`WP_paths`).
`A7S3`: (A20) for `0 ≤ g`, `|s| ≤ 1/2` (this is what `InpB` needs; for `g < 0` the path measure of FH.PB_PM is cut to 0 by `er`, so `A7S2` cannot hold there). `exact_of3`: `Zrep(F_0) = ZexP` from it.
NAMED `B3S`: for one valid marked configuration (connected or not) the integral of the path model with its marks and the veto is `e^{-vνV} · g^{pins} · WP` (`WP` is an integral over the same free events by `WP_paths`; what remains is the change from site labels to letters and the order of simultaneous marks).
NAMED `C3S`: (c), splitting of the configurations into families of connected ones.
PROVED: `one_conf` ((A20) before the splitting, from `B3S`), `A7S3_of` (from both). No axioms, no `sorry`.
-/
import FH.PD_WP
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FHG
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
/-- NAMED: **(A20)** for nonnegative rates -/
def A7S3 (g : ℝ) : Prop := ∀ y : FHG.Fld, y.hor = hor → |y.s| ≤ 1 / 2 → Mid b ε P hor d J g (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ)
/-- **the exact trace** from `A7S3` -/
theorem exact_of3 (hD : D.Good) (hε : 0 < ε) (hd : 4 ≤ d) {κ g : ℝ} (h7 : A7S3 b ε P hor d J g) {y : FHG.Fld} (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    Zrep (Pot.zero _) (F0B b ε P hor d J κ g) (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) :=
  (FH.PC.A10S_of b ε P hor d J hD.τpos κ g (FH.PC.A25S_of b hD hε P hor d J hd κ) y hy).trans (h7 y hy hs)
/-- NAMED: **labels to letters** for one configuration -/
def B3S (g : ℝ) : Prop := ∀ y : FHG.Fld, y.hor = hor → |y.s| ≤ 1 / 2 → ∀ ω : (𝐘).Ω, Valid true ω → ω.2 ∈ Simp ω.1.1 J →
  W20 b ε P hor d J g (FH.W.cx y) (fun _ : Fin 1 => ω) = (Real.exp (-(y.v * P.ν * FHG.tvol d J)) : ℂ) * (gP b ε hor d g ω * WP (Y := 𝐘) (Vor b d P.μ y g) J ω)
/-- NAMED: **(c)**: "each marked configuration is the disjoint union of its connected pieces", with signs and times -/
def C3S (g : ℝ) : Prop := ∀ y : FHG.Fld, y.hor = hor → |y.s| ≤ 1 / 2 →
  ∫ ω in {ω : (𝐘).Ω | Valid true ω}, swF b ε P hor d J (FH.W.cx y) ω * W20 b ε P hor d J g (FH.W.cx y) (fun _ : Fin 1 => ω) ∂(𝐘).ref J = Mid b ε P hor d J g (FH.W.cx y)
lemma val_meas : MeasurableSet {ω : (𝐘).Ω | Valid true ω} := by
  have e : {ω : (𝐘).Ω | Valid true ω} = ⋃ Z : Finset (Sl d × Fin 1), {ω : (𝐘).Ω | Valid true ω ∧ foot 1 1 ω = Z} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  rw [e]; exact MeasurableSet.iUnion fun Z => FH.PC.foot_meas 1 Z
/-- **(A20) before the splitting** -/
theorem one_conf (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (h3 : B3S b ε P hor d J g) (y : FHG.Fld) (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) = ∫ ω in {ω : (𝐘).Ω | Valid true ω}, swF b ε P hor d J (FH.W.cx y) ω * W20 b ε P hor d J g (FH.W.cx y) (fun _ : Fin 1 => ω) ∂(𝐘).ref J := by
  classical
  rw [(zexp_marked hD b ε hor d P J hε hev hd hτ y hy g).2, ← integral_const_mul, ← integral_indicator (val_meas b ε hor d)]
  refine integral_congr_ae ((FH.PC.ref_simp 𝐘 (J:ℝ)).mono fun ω hω => ?_)
  dsimp only; unfold Ia
  by_cases v : Valid true ω
  · rw [if_pos v, Set.indicator_of_mem (show ω ∈ {ω : (𝐘).Ω | Valid true ω} from v), h3 y hy hs ω v hω]; ring
  · rw [if_neg v, Set.indicator_of_notMem (show ω ∉ {ω : (𝐘).Ω | Valid true ω} from v), mul_zero]
/-- **(A20)** from the two named statements -/
theorem A7S3_of (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (h3 : B3S b ε P hor d J g) (hc : C3S b ε P hor d J g) : A7S3 b ε P hor d J g :=
  fun y hy hs => (hc y hy hs).symm.trans (one_conf b ε P hor d J hD hε hev hd hτ h3 y hy hs).symm
end
end FH.PD
#print axioms FH.PD.exact_of3
#print axioms FH.PD.A7S3_of
