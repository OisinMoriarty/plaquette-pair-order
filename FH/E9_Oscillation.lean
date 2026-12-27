/-
FH.E9_Oscillation. An ordered increment carrying a definite fraction of the central energy.
-/
import FH.E9_Maximum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

def oscC (C K : ℝ) := 128 * (16*(4*C)^2/(1/2)^2 * (3*K^2))

theorem oscC_pos (hc : 0 < C) (hk : 0 < K) : 0 < oscC C K := by unfold oscC;positivity

theorem big_osc (hs : 0 < s) (a : 2*s < R) (k : Profiles K)
    (h : Law C F A t L) (sol : Solution (Qs R x) A u P)
    (e : 0 < en (Qs s x) P) :
    ∃ z ∈ Qs (2*s) x, en (Qs s x) P ≤ oscC C K * s * (u z-u x)^2 := by
  have r : s < 2*s := by linarith
  have u₁ : W12 (Qs R x) (fun z => u z-u x) P := by
    simpa only [sub_zero] using sol.weak.minus (const_pair (u x) R x)
  have z := sol.mono (box_sub a.le x)
  have hc := h.data.Cpos
  have hk := k.1
  have b := caccioppoli (by norm_num : (0:ℝ)<1/2) (by positivity : 0 < (4*C)^2)
    a u₁ (h.apply₂ z.weak.gr) z.free (fun _ _ => h.coercive _) (fun _ _ => h.size _)
    (cutoff_test r x) r.le (fun _ q => cutoff_one r q) (fun y _ => (k.2 r x).grad_sq y)
  let M := en (Qs s x) P / (oscC C K * s)
  have d := oscC_pos hc hk
  by_contra! w
  have j : IntegrableOn (fun _ => M) (Qs (2*s) x) := integrableOn_const (box_fin _ _).ne
  have nn := (u₁.fn.mono (box_sub a.le x)).isq
  have f := setIntegral_mono_on nn j (meas_Qs _ _) (fun y hy =>
    (lt_div_iff₀ (by positivity : 0 < oscC C K*s)).mpr
      (by rw [mul_comm];exact w y hy) |>.le)
  rw [setIntegral_const,smul_eq_mul,box_vol x (by positivity)] at f
  have v : en (Qs s x) P ≤ en (Qs s x) P / 2 := by
    apply b.trans
    refine (mul_le_mul_of_nonneg_left f (by positivity)).trans_eq ?_
    rw [show 2*s-s=s by ring]
    unfold M oscC
    field_simp
    ring
  linarith only [e,v]

theorem start_osc (hs : 0 < s) (a : 2*s < R) (k : Profiles K)
    (h : Law C F A t L) (sol : Solution (Qs R x) A u P)
    (e : 0 < en (Qs s x) P) :
    ∃ z ∈ Qs (2*s) x, ∃ v : V, ‖v‖ < 2*s ∧ 0 < diff u v z ∧
      en (Qs s x) P ≤ oscC C K * s * (diff u v z)^2 := by
  obtain ⟨y,hy,b⟩ := big_osc hs a k h sol e
  have d := box_mem.mp hy
  rcases lt_trichotomy (u x) (u y) with p|p|p
  · refine ⟨x,box_mem.mpr (by rw [dist_self];positivity),y-x,by rwa [←dist_eq_norm],?_⟩
    rw [diff,add_sub_cancel]
    exact ⟨sub_pos.mpr p,b⟩
  · rw [p,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at b
    exact (not_le.mpr e b).elim
  · refine ⟨y,hy,x-y,by rwa [←dist_eq_norm,dist_comm],?_⟩
    rw [diff,add_sub_cancel]
    exact ⟨sub_pos.mpr p,by rwa [show (u x-u y)^2 = (u y-u x)^2 by ring]⟩

#print axioms start_osc
end FHE.Interior
