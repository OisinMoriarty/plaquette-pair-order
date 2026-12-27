import FH.H22_Near
import FH.HX_WJ
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {f : Vec → ℝ}

theorem mvt_in (p : FHE.Smooth f) {A B C : Vec} (a : A ∈ zone) (b : B ∈ zone)
    (ac : dist A C ≤ r) (bc : dist B C ≤ r) :
    ∃ Z ∈ zone, dist Z C ≤ r ∧
      f B - f A = FHE.dot (FHE.grad f Z) (B-A) := by
  have dd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (A + s • (B-A)))
      (FHE.dot (FHE.grad f (A + s • (B-A))) (B-A)) s := by
    intro s
    have d : HasDerivAt (fun u : ℝ => A + u • (B-A)) (B-A) s := by
      simpa using ((hasDerivAt_id s).smul_const (B-A)).const_add A
    rw [← FHE.fd_dot]
    exact (p.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s d
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope _ _ one_pos
    (fun s _ => (dd s).continuousAt.continuousWithinAt) (fun s _ => dd s)
  have hm : A + s • (B-A) ∈ segment ℝ A B := by
    exact ⟨1-s,s,sub_nonneg.mpr hs.2.le,hs.1.le,by ring,by module⟩
  refine ⟨_,(convex_Icc (0 : Vec) 1).segment_subset a b hm,?_,?_⟩
  · exact (convex_closedBall C r).segment_subset ac bc hm
  · simpa only [one_smul,zero_smul,add_zero,add_sub_cancel,sub_zero,div_one] using e.symm

#print axioms mvt_in
end FH.H22
