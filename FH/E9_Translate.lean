/-
FH.E9_Translate. Quadratic translation bounds from weak gradients by approximation.
-/
import FH.E9_Lines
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

theorem mass₂_translation (h : L2s (Qs R x) f) (hv : ‖v‖ + s ≤ R) :
    mass₂ (Qs s x) (fun y => f (y+v)) ≤ mass₂ (Qs R x) f := by
  rw [mass₂,translate_int (fun y => f y^2)]
  exact mass₂_le h (move_sub hv x)

theorem Two.move (h : Two (Qs R x) φ f) (hv : ‖v‖ + s ≤ R) :
    Two (Qs s x) (fun n y => φ n (y+v)) (fun y => f (y+v)) :=
  ⟨fun n => (h.seq n).move hv,h.lim.move hv,squeeze_zero (fun _ => nn₂ _ _)
    (fun n => mass₂_translation ((h.seq n).sub h.lim) hv) h.tv⟩

theorem Two.delta (h : Two (Qs R x) φ f) (hv : ‖v‖ + s ≤ R) :
    Two (Qs s x) (fun n => diff (φ n) v) (diff f v) :=
  (h.move hv).sub (h.mono (box_sub (by linarith only [hv,norm_nonneg v]) x))

theorem _root_.FHE.L2s.delta (h : L2s (Qs R x) f) (hv : ‖v‖ + s ≤ R) :
    L2s (Qs s x) (diff f v) := ((Two.const h).delta hv).lim

theorem approximation (hs : s < R) (h : W12 (Qs R x) u P) :
    ∃ φ : ℕ → V → ℝ, (∀ n, Smooth (φ n)) ∧ Two (Qs s x) φ u ∧
      VTwo (Qs s x) (fun n => grad (φ n)) P :=
  ⟨_, moll_sm (sub_pos.mpr hs) (meas_Qs R x) h.fn,
    moll_two (sub_pos.mpr hs) (meas_Qs R x) h.fn (box_sub hs.le x),
    moll_dtwo (sub_pos.mpr hs) (meas_Qs R x) h (box_sub hs.le x) (thicker hs x)⟩

theorem weak_diff (h : W12 (Qs R x) u P) (hv : ‖v‖ + s < R) :
    mass₂ (Qs s x) (diff u v) ≤ sq v * en (Qs R x) P := by
  obtain ⟨r,hr,k⟩ := exists_between hv
  obtain ⟨φ,g,a,b⟩ := approximation k h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (en_mono h.gr (box_sub k.le x)) (sq_nn _))
  exact le_of_tendsto_of_tendsto (a.delta hr.le).mass (b.energy.const_mul (sq v))
    (Eventually.of_forall fun n => smooth_diff (g n) hr.le x)

theorem _root_.FHE.DivFree.minus (h : DivFree U J) (g : DivFree U P)
    (j : L2v U J) (p : L2v U P) : DivFree U (fun y => J y - P y) := by
  intro η hη
  rw [ip_comm,ip_sub hη.gr₂ j p,ip_comm _ _ J,ip_comm _ _ P,h η hη,g η hη,sub_self]

theorem Solution.move (h : Solution (Qs R x) A u P) (hv : ‖v‖ + s ≤ R) :
    Solution (Qs s x) A (fun y => u (y+v)) (fun y => P (y+v)) :=
  ⟨h.weak.move hv,h.free.move hv⟩

theorem Solution.mono (h : Solution (Qs R x) A u P) (e : W ⊆ Qs R x) :
    Solution W A u P :=
  ⟨h.weak.mono (meas_Qs R x) e,h.free.mono (meas_Qs R x) e⟩

#print axioms weak_diff
end FHE.Interior
