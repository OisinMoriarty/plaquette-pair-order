/- The exposed price on one ray. Only differentiability and the
   quadratic lower bound of D.16(i) are required. -/
import FH.D_Stmt1
import FH.ER_E3
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

variable {q : V3_D → ℝ} {z v : V3_D} {ω c : ℝ}

lemma fenchel (hc : 0 < c) (lo : ∀ w, c * V3_D.sq w ≤ q w) (z v : V3_D) :
    dot3_D z v - q z ≤ qstar q v := by
  refine le_ciSup (show BddAbove (Set.range fun w => dot3_D w v - q w) from ?_) z
  refine ⟨V3_D.sq v / (4*c),?_⟩
  rintro _ ⟨w,rfl⟩
  have h1 : 0 ≤ ∑ i, (v i - 2*c*w i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i, (v i - 2*c*w i)^2 =
      V3_D.sq v - 4*c*dot3_D w v + 4*c^2*V3_D.sq w := by
    simp only [V3_D.sq,dot3_D,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [le_div_iff₀ (by positivity)]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (lo w) hc.le]

lemma action (hg : HasGrad q z v) (x : V3_D) :
    fderiv ℝ q z x = dot3_D x v := by
  have e : ∑ i, x i • (Pi.single i 1 : V3_D) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc _ = fderiv ℝ q z (∑ i, x i • (Pi.single i 1 : V3_D)) := congrArg _ e.symm
    _ = _ := by simp only [map_sum,map_smul,hg.2,smul_eq_mul,dot3_D]

lemma ray (hg : HasGrad q z v) (x : V3_D) (hw : 0 < ω) :
    ∃ t > 0, q (z + t • x) ≤ q z + t * (dot3_D x v + ω) := by
  have h1 : HasDerivAt (fun t : ℝ => q (z + t • x)) (dot3_D x v) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const x).const_add z
    have h3 : HasFDerivAt q (fderiv ℝ q z) (z + (0:ℝ) • x) := by simpa using hg.1.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0:ℝ) h2
    rwa [action hg] at h4
  have hx := h1.tendsto_slope_zero_right.eventually_le_const
    (show dot3_D x v < dot3_D x v + ω by linarith)
  obtain ⟨t,h,ht'⟩ := (hx.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  simp only [smul_eq_mul,zero_smul,add_zero,zero_add] at h
  rw [inv_mul_le_iff₀ ht'] at h
  exact ⟨t,ht',by linarith⟩

end FH.J8
#print axioms FH.J8.ray
