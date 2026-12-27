/-
FH.E9_Increment. Local translation control for all components of the gradient and of the flux.
-/
import FH.E9_Translate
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

def deltaV (P : V → V) (v y : V) := P (y+v) - P y

theorem Solution.delta (h : Solution (Qs R x) A u P) (ha : Law C F A t L)
    (hv : ‖v‖ + s ≤ R) :
    W12 (Qs s x) (diff u v) (deltaV P v) ∧
    L2v (Qs s x) (deltaV (fun y => A (P y)) v) ∧
    DivFree (Qs s x) (deltaV (fun y => A (P y)) v) := by
  have e := h.mono (box_sub (by linarith only [hv,norm_nonneg v] : s ≤ R) x)
  have b := h.move hv
  have j := ha.apply₂ e.weak.gr
  have k := ha.apply₂ b.weak.gr
  exact ⟨b.weak.minus e.weak,k.sub j,b.free.minus e.free k j⟩

theorem increment_bound (h : Solution (Qs R x) A u P) (ha : Law C F A t L)
    (hs : s < R) :
    ∃ δ > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ v : V, ‖v‖ < δ →
      en (Qs s x) (deltaV P v) ≤ B * sq v := by
  obtain ⟨a,sa,ar⟩ := exists_between hs
  obtain ⟨b,ab,br⟩ := exists_between ar
  obtain ⟨K,hk,k⟩ := uniform_profile
  have hl := ha.bound
  have he := en_nn (Qs R x) P
  have ht := ha.pos
  refine ⟨R-b,sub_pos.mpr br,
    16*L/(2*t)^2*(3*(K/(a-s))^2)*en (Qs R x) P, by positivity,?_⟩
  intro v hv
  obtain ⟨hw,j,d⟩ := h.delta ha (show ‖v‖ + b ≤ R by linarith)
  have sub := box_sub ab.le x
  have e := caccioppoli (by positivity : 0 < 2*t) hl ab hw (j.mono sub)
    (d.mono (meas_Qs b x) sub) (fun y _ => ha.strict (P (y+v)) (P y))
    (fun y _ => ha.lip (P (y+v)) (P y)) (cutoff_test sa x) sa.le
    (fun _ hy => cutoff_one sa hy) (fun y _ => (k sa x).grad_sq y)
  have f := weak_diff h.weak (show ‖v‖ + a < R by linarith)
  exact e.trans ((mul_le_mul_of_nonneg_left f (by positivity)).trans_eq (by ring))

def TransControl (U : Set V) (f : V → ℝ) :=
  ∃ δ > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ v : V, ‖v‖ < δ → mass₂ U (diff f v) ≤ B * sq v

theorem component_control (h : Solution (Qs R x) A u P) (ha : Law C F A t L)
    (hs : s < R) (i : Fin 3) :
    TransControl (Qs s x) (fun y => P y i) ∧
    TransControl (Qs s x) (fun y => A (P y) i) := by
  obtain ⟨δ,d,B,k,e⟩ := increment_bound h ha hs
  have l := ha.bound
  have p := lt_min d (sub_pos.mpr hs)
  constructor
  · refine ⟨_,p,B,k,?_⟩
    intro v hv
    have j := (h.delta ha (show ‖v‖ + s ≤ R by linarith [(lt_min_iff.mp hv).2])).1.gr
    exact (integral_mono (j.comp i).isq j.isq (fun y => coord_sq _ i)).trans
      (e _ (lt_min_iff.mp hv).1)
  · refine ⟨_,p,L*B,mul_nonneg l.le k,?_⟩
    intro v hv
    obtain ⟨w,j,_⟩ := h.delta ha (show ‖v‖ + s ≤ R by linarith [(lt_min_iff.mp hv).2])
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (e _ (lt_min_iff.mp hv).1) l.le)
    unfold en
    rw [← integral_const_mul]
    exact integral_mono (j.comp i).isq (w.gr.isq.const_mul _)
      fun y => (coord_sq _ _).trans (ha.lip (P (y+v)) (P y))

#print axioms component_control
end FHE.Interior
