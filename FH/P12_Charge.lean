/- Angular and disjointness fees depending on the size of the whole test family are absorbed at one width. -/
import FH.P12_Trace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

theorem Quotes.award (hq : Quotes μ H (S.image (rot o)) R.r α ε C U V σ)
    (hs : Thin.Size R S n C σ ε K B τ₀) (hb : 0 < R.b) :
    Paid μ (fun fl => ∑ p ∈ S, Thin.award R hb H o B τ₀ fl p)
      (196608/ε * Patch.rate U V σ R.r) := by
  have hU := zero_le_one.trans hq.base
  have hV := (Nat.cast_nonneg _).trans hq.size
  obtain ⟨t,ht,hw,h⟩ := hq.costs n hs.npos hs.short
  have hi : 0 ≤ Patch.rate U V σ n := by unfold Patch.rate;positivity
  refine (Thin.award_paid (h o) hq.tilts hs hi hq.pos.le hq.price ht hw hb).cost ?_
  have eh := hq.tilts.pos
  have hp := R.pos
  have hr : Patch.rate U V σ n ≤ Patch.rate U V σ R.r :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      R.pos hs.wide (sub_nonpos.mpr hq.upper)) hV)
  have hu : 1 ≤ Patch.rate U V σ R.r :=
    hq.base.trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_left (show Patch.rate U V σ n + 2 ≤
    3 * Patch.rate U V σ R.r by linarith) (by positivity :
    (0:ℝ) ≤ 65536/ε)).trans_eq (by ring)

theorem Patch.remainder (R : Patch) (h : Data μ S F R.r δ A V σ)
    (hs : σ ≤ 1) (hd : R.r ≤ C * (2:ℝ)^R.m) (hc : 32*C*δ ≤ 1) (d : Depth) :
    Bill μ S (R.test F) (Thin.broad R F d)
      (R.r^2/4) (R.r^2*(8*C*Patch.rate A V σ R.r)) :=
  Bill.masked (R.broad h hs hd hc ((R.test_unit F).masked _)).bill (by positivity)

#print axioms Quotes.award
#print axioms Patch.remainder
end FH.QG.SH.MF.Tr
