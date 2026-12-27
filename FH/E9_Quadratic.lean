/-
FH.E9_Quadratic. Quadratic envelope and elementary estimates.
-/
import FH.ER_E3
import FH.HX_WG
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem sq_sub (v w : V) : sq (v-w) = sq v - 2*dot v w + sq w := by
  rw [sub_eq_add_neg,sq_add,dot_neg,sq_neg'];ring

theorem sq_mid (x y : V) :
    sq ((1/2:ℝ) • x + (1/2:ℝ) • y) = (sq x+sq y)/2 - sq (x-y)/4 := by
  rw [sq_add,sq_smul,sq_smul,dot_smul_left,dot_smul,sq_sub];ring

theorem quad_bound (x y : V) : sq (x+y) ≤ 2*sq x + 2*sq y := by
  have h := sq_nn (x-y)
  rw [sq_sub] at h
  rw [sq_add];linarith

theorem cross (ht : 0 < t) (x y : V) : dot x y ≤ t*sq x + t⁻¹*sq y := by
  have h := sq_nn (t • x - y)
  rw [sq_sub,sq_smul,dot_smul_left] at h
  have m := mul_nonneg ht.le (sq_nn x)
  have n := sq_nn y
  field_simp
  nlinarith [sq_nn x]

def obj (q : V → ℝ) (K : ℝ) (p a : V) := q a + K * sq (p-a)

theorem obj_min (h : E1 q 1 ω) (hk : 0 ≤ K) (p : V) :
    ∃ a, ∀ b, obj q K p a ≤ obj q K p b := by
  have hf : Continuous (obj q K p) :=
    h.cont.add (continuous_const.mul (sq_cont.comp (continuous_const.sub continuous_id)))
  have h0 : 0 ≤ obj q K p 0 := add_nonneg (h.nn _) (mul_nonneg hk (sq_nn _))
  let M := Real.sqrt (obj q K p 0)
  have hn : (0:V) ∈ {y : V | nE (y-0) ≤ M} := by
    simpa only [sub_zero,nE_zero,Set.mem_setOf_eq] using Real.sqrt_nonneg (obj q K p 0)
  obtain ⟨a,_,ha⟩ := (ball_compact 0 M).exists_isMinOn ⟨0,hn⟩ hf.continuousOn
  refine ⟨a,fun b => ?_⟩
  by_cases hb : nE (b-0) ≤ M
  · exact ha hb
  apply le_trans (ha hn)
  rw [sub_zero] at hb
  have hm := pow_le_pow_left₀ (show 0 ≤ M from Real.sqrt_nonneg _) (le_of_not_ge hb) 2
  unfold M at hm
  rw [Real.sq_sqrt h0,nE_sq] at hm
  unfold obj at *
  linarith only [hm,h.lo b,mul_nonneg hk (sq_nn (p-b))]

theorem closed_tangent (h : ∀ s : ℝ, 0 < s → s < 1 → t ≤ s*M) : t ≤ 0 := by
  have c : Continuous (fun s : ℝ => s*M) := continuous_id.mul continuous_const
  have g := c.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  have k : ∀ᶠ s in 𝓝[>] (0:ℝ), t ≤ s*M := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with s hs h1 using h s hs h1
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds g k

#print axioms obj_min
#print axioms closed_tangent
end FHE.Interior
