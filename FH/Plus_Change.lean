/-
The stage, its histories and every value of the ordinary prefix are independent
of the auxiliary price and disc used to prove estimates at the zero field.
-/
import FH.Plus_Thin
import FH.R6_Pref
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6.CN
open FH.C FH.HI FH.PA FH.PB Classical
open FHG (Fix3 Par)
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m g A : ℝ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {k : ℕ}


def narrow (cst : CstF) (A : ℝ) : CstF := fun F a b r e => thin (cst F a b r e) A

theorem stage_narrow {M : PM} {c : Cst} {R : ℝ} {F₀ : Fam M g} (A : ℝ) (k : ℕ) :
    stage (thin c A) R F₀ k = stage c R F₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stage,stage,ih]; rfl

theorem stB_narrow (A : ℝ) (k : ℕ) :
    FH.R6.stB D b (narrow cst A) F q μ m d J hor g k =
      FH.R6.stB D b cst F q μ m d J hor g k := by
  exact stage_narrow (c:=cq cst F q) A k

theorem prefTB_narrow (A : ℝ) (k : ℕ) (y : FHG.Fld) :
    FH.R6.prefTB D b (narrow cst A) F q μ m d J k y g =
      FH.R6.prefTB D b cst F q μ m d J k y g := by
  funext X ω mk
  unfold FH.R6.prefTB FH.R6.valB
  rw [stB_narrow]

theorem cx_zero : FH.W.cx FHG.Fld.zero = 0 := by
  funext i
  fin_cases i <;> simp [FH.W.cx,FHG.Fld.zero]

theorem cx_zero_le {c : Cst} {R : ℝ} (hc : c.Ok) (h1 : 1 ≤ R) (k : ℕ) :
    ‖FH.W.cx FHG.Fld.zero‖ ≤ c.del R k := by
  rw [cx_zero,norm_zero]
  exact (del0 hc h1 k).le

/-- Only the nonseparated fields are extracted here for the ordinary increments. -/
theorem pre_narrow
    {mG : MeasurableSpace (Finset (MkB d J))} {ok : Finset (RC d J) → Finset (MkB d J) → Prop}
    (h : Pre5 mG ok agB (thin (cq cst F q) A) q.R₀ k
      (FH.R6.stB D b cst F q μ m d J hor g k).1 (FH.R6.stB D b cst F q μ m d J hor g k).2) :
    FH.R6.Pre5 mG ok agB (cq (narrow cst A) F q) q.R₀ k
      (FH.R6.stB D b (narrow cst A) F q μ m d J hor g k).1
      (FH.R6.stB D b (narrow cst A) F q μ m d J hor g k).2 := by
  rw [stB_narrow]
  exact ⟨h.lab,h.pot,h.c17,h.B,fun a => (h.okm a).1⟩

end FH.R6.CN
#print axioms FH.R6.CN.prefTB_narrow
#print axioms FH.R6.CN.pre_narrow

