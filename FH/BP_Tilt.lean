/-
FH.BP_Tilt. A finite upper bound at opposite tilt transfers an arbitrary zero-field lower bound. Only the envelope is integrated as a measurable summand.
-/
import FH.BP_Envelope
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Sh
variable {P : Params} {b : Fin 3 → ℝ} {Q : Box} {g M x : ℝ} {Φ : MPot}
  {e : ExtM} {lam : Record}

theorem opp (hb : n3 b ≤ 1) : n3 (-b) ≤ 1 := by simpa [n3] using hb

theorem integrated (hw : Window M P) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : n3 b ≤ 1)
    (hp : U.PotOkM P.ε₀ Φ) (h : 1 ≤ Q.len) (e : ExtM) (lam : Record) (t : ℝ) :
    E t * Zo P g 0 Φ e Q lam + E t * Zo P g 0 Φ e Q lam ≤
      Zo P g b Φ e Q lam + E (t+t) * E (limit P M Q) := by
  have bound {n : ℕ} := major_bound (n:=n) hw hg hg1 (opp hb) (phi_boundF hp hw.nn h e []) lam.wlo lam.whi lam.timed
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_left' (major_le (opp hb) Q P M) _))
  simp only [Zo,ZoF,kernelF,mul_one,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ (E_ne t),← lintegral_const_mul' _ _ (E_ne (t+t)),
    ← lintegral_add_right _ (measurable_const (a := E (t+t) * major P M Q (-b) ev))]
  exact le_trans (le_lintegral_add _ _) (lintegral_mono fun ts =>
    (reflect_le P g b (PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ts ev t).trans
      (add_le_add le_rfl (mul_le_mul_left' (bound ts ev) _)))

theorem cancel_cost {z y : ℝ≥0∞} {B : ℝ} (h : E x ≤ z)
    (u : ∀ t : ℝ, E t * z + E t * z ≤ y + E (t+t) * E B) : E (2*x-B) ≤ y := by
  have q := mul_le_mul_left' h (E (x-B))
  have r := (add_le_add q q).trans (u (x-B))
  rw [← E_add,← E_add,show x - B + x = 2*x - B by ring,
    show x - B + (x - B) + B = 2*x - B by ring,add_comm y] at r
  exact ENNReal.le_of_add_le_add_left (E_ne _) r

theorem tilt_lower (hw : Window M P) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : n3 b ≤ 1)
    (hp : U.PotOkM P.ε₀ Φ) (h : 1 ≤ Q.len) (hl : lower x (Zo P g 0 Φ e Q lam)) :
    lower (2*x-limit P M Q) (Zo P g b Φ e Q lam) :=
  lower_of (cancel_cost (of_lower hl) (integrated hw hg hg1 hb hp h e lam))

#print axioms tilt_lower
end FH.BP
