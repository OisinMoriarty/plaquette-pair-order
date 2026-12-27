/-
Exact drift identity for the actual primitive on the support used in its trials.
-/
import FH.CY_TCoeff
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.AR
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

omit [NeZero J] in
theorem active (w : swF b ε P hor d J 0 u ≠ 0) : Entries b ε hor d u := by
  intro i q
  apply w
  unfold swF
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q,mul_zero,mul_zero]),zero_mul]

theorem signed (hD : D₀.Good) (b : SBas D₀) (ε : ℝ) (P : Params) (hor : Bool) (κ : ℝ)
    (Z : (F0B b ε P hor d J κ 0).ι) (θ : (Ysy b ε hor d).Ω × Bool)
    (f : cfg b ε hor d J Z.1 θ.1) (p : Enters V.1 Z.1)
    (a : NoSrc (((F0B b ε P hor d J κ 0).lab Z).marks θ)) (v : Fin 3 → ℝ) :
    swF b ε P hor d J (tilt v) θ.1 =
      credit V.1 v (((F0B b ε P hor d J κ 0).lab Z).marks θ) * swF b ε P hor d J 0 θ.1 := by
  rw [sw_change]
  by_cases w : swF b ε P hor d J 0 θ.1 = 0
  · rw [w,mul_zero,mul_zero]
  obtain ⟨h,e⟩ := count_marks b ε P hor κ 0 Z θ f a V.1 v
  unfold credit
  exact congrArg (fun r : ℝ => Complex.exp (r:ℂ) * swF b ε P hor d J 0 θ.1)
    ((tally hD p f (active w) h v).trans e.symm)

theorem primitive (hD : D₀.Good) (b : SBas D₀) (ε : ℝ) (P : Params) (hor : Bool) (κ : ℝ)
    (Z : (F0B b ε P hor d J κ 0).ι) (θ : (Ysy b ε hor d).Ω × Bool)
    (p : Enters V.1 Z.1) (a : NoSrc (((F0B b ε P hor d J κ 0).lab Z).marks θ))
    (v : Fin 3 → ℝ) (ω G s) :
    ((F0B b ε P hor d J κ 0).lab Z).f ω G θ s (tilt v) =
      credit V.1 v (((F0B b ε P hor d J κ 0).lab Z).marks θ) *
        ((F0B b ε P hor d J κ 0).lab Z).f ω G θ s 0 := by
  change (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 (tilt v) else 0)
    = _ * (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 0 else 0)
  split_ifs with f
  · unfold f0
    rw [signed hD b ε P hor κ Z θ f p a]
    ring
  exact (mul_zero _).symm

#print axioms primitive
end FH.CY
