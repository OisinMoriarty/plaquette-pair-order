/-
Bound both prefix and suffix violations using binary rows and an excess estimate on the last partial row.
-/
import FH.DT_RowFee
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

theorem split4_abs (f : Tile → ℝ) (T : Tile) (hr : 0 ≤ r) :
    r * |split4 f T| ≤ split4 (fun U => r*|f U|) T := by
  unfold split4
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))) hr

theorem two_rows (g F : Tile → ℝ) (T : Tile) (a b : ℝ)
    (u : ∀ i k, g (sub T i k) ≤ a + F (sub T i k))
    (v : (∀ i, g (sub T i 0) ≤ b + F (sub T i 0)) ∨ (∀ i, g (sub T i 1) ≤ b + F (sub T i 1))) :
    split4 g T ≤ 2*b + 2*a + split4 F T := by
  unfold split4
  rcases v with v|v
  · linarith [v 0,v 1,u 0 1,u 1 1]
  · linarith [v 0,v 1,u 0 0,u 1 0]

theorem segments (hq : 0 < Q.s) (hl : Q.OnLattice) (hr : 0 ≤ r) (hh : 0 < H)
    (ht : TrueTimes lam) (hp : Split p θ) (P : Params) (C : ℝ) (n : ℕ) (T : Tile)
    (hf : T.f.temporal = false) :
    r*|seg Q lam p T| ≤ rest r H C n (T.width Q) + pay P Q lam r H C n T := by
  induction n generalizing T with
  | zero =>
    refine (mul_le_mul_of_nonneg_left (seg_le Q lam p T) hr).trans ?_
    have h := mul_le_mul_of_nonneg_left
      (le_max_right 0 ((KP Q lam T:ℝ)-C*T.width Q^2)) hr
    rw [rest,pay,excess]
    push_cast
    linarith [fee_nn hq hr hh P lam T]
  | succ n ih =>
    rw [seg_split hl]
    refine (split4_abs _ _ hr).trans ?_
    have f {i k} (e : Flat Q lam p (sub T i k)) :
        r * |seg Q lam p (sub T i k)| ≤ r^2*(T.width Q/2)/H + pay P Q lam r H C n (sub T i k) := by
      simpa only [width_sub] using flat_pay hq hr hh (T := sub T i k) hf e P C n
    refine le_trans (two_rows _ (pay P Q lam r H C n) T (rest r H C n (T.width Q/2))
      (r^2*(T.width Q/2)/H) ?_ ?_) ?_
    · intro i k
      simpa only [width_sub] using ih (sub T i k) hf
    · exact (flat_sub Q ht hf hp).imp (fun h i => f (h i)) (fun h i => f (h i))
    · rw [rest_kids,pay]
      exact add_le_add le_rfl (le_add_of_nonneg_left (fee_nn hq hr hh P lam T))

theorem bad_seg (h : Bad P P.h₀ Q lam T) (hf : T.f.temporal = false) :
    ∃ p θ, Split p θ ∧ P.h₀*T.width Q^2 < |seg Q lam p T| := by
  rw [Bad,if_neg (by simp [hf])] at h
  obtain ⟨θ,u|u⟩ := h
  · exact ⟨fun t => decide (t<θ),θ,⟨⟨true,fun _ h => decide_eq_true h⟩,
      ⟨false,fun _ h => decide_eq_false (not_lt.2 h)⟩⟩,u⟩
  · exact ⟨fun t => decide (θ≤t),θ,⟨⟨false,fun _ h => decide_eq_false (not_le.2 h)⟩,
      ⟨true,fun _ h => decide_eq_true h⟩⟩,u⟩

theorem bad_pay (hq : 0 < Q.s) (hl : Q.OnLattice) (hr : 0 ≤ r) (hh : 0 < H)
    (ht : TrueTimes lam) (hf : T.f.temporal = false)
    (hw : T.width Q = r) (hh₀ : 0 < P.h₀)
    (sm : rest r H C n r ≤ P.h₀*r^3/2) :
    (if Bad P P.h₀ Q lam T then r^3 else 0) ≤ (2/P.h₀) * pay P Q lam r H C n T := by
  split
  next bad =>
    obtain ⟨p,θ,hp,u⟩ := bad_seg bad hf
    have d := segments hq hl hr hh ht hp P C n T hf
    rw [hw] at u d
    rw [div_mul_eq_mul_div,le_div_iff₀ hh₀]
    linarith [mul_le_mul_of_nonneg_left u.le hr]
  · exact mul_nonneg (by positivity) (pay_nn hq hr hh _ _ _ _ _)

end Rows
end FH.DT
#print axioms FH.DT.Rows.bad_pay
