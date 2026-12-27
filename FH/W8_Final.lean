/-
FH.W8_Final. The frame hypothesis for Lemma F.1, including the
zero-flux limit and the comparison for arbitrary real time faces.
-/
import FH.W8_Limits
import FH.W8_Size
import FH.R5_Item3
open Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.W8
open FH
variable {X : Fixd}

set_option maxHeartbeats 550000 in
theorem frame (rk : RankRule) (hX : FixOk X) (hB : 8192 ≤ (X.P₀.B:ℝ))
    (h₀ : 4 ≤ X.P₀.h₀ * (X.P₀.B:ℝ)^2) : FH.U.Y.Core_F1_frame (tol X.P₀.B) rk X := by
  classical
  let C := max (14 * tol X.P₀.B) (4 * (8 * (X.P₀.τ*X.Cst)+6))
  have b : 0 < tol X.P₀.B := by unfold tol; unfold b₀; positivity
  refine ⟨4*X.Cst,C,lt_max_of_lt_left (by positivity),fun c h Q hQ => ?_⟩
  have ready : ∀ᶠ n in atTop, 4*tol X.P₀.B ≤ (c n).D ∧
      192 * (c n).D^(2+(c n).P.σ) ≤ TT (c n).P ⊤ (c n).D := by
    filter_upwards [h.old.top.eventually_ge_atTop (4 * tol X.P₀.B),
      h.old.top.eventually (surface hX)] with n g a
    exact ⟨g,a _ (h.old.pri n).same⟩
  obtain ⟨N, r⟩ := eventually_atTop.1 ready
  have make : ∀ n, ∃ R, N ≤ n → Thin R (inner (c n).P (Q n)) ∧
      R.IsNearCube (tol (c n).P.B) ∧ R.s = (Q n).s ∧
      R.ph = (Q n).ph ∧ ∀ j : ℤ, η < |R.t0-j| ∧ η < |R.t1-j| := by
    intro n
    by_cases hn : N ≤ n
    · have e := (h.old.pri n).same.2.2.2.2.2.2.2.2.1
      obtain ⟨R,t⟩ := trim (P := (c n).P) (hQ n).1 (by rw [e]; exact hB)
        (by rw [e,(hQ n).2]; exact (r n hn).1)
      exact ⟨R,fun _ => t⟩
    · exact ⟨Q n,fun l => (hn l).elim⟩
  choose R s using make
  refine ⟨R, fun n => word (c n).P.ν (R n).ph.o.2, N, fun n hn => ?_,
    flux_lim hX h (eventually_atTop.2 ⟨N,fun n hn => (s n hn).2.1.1⟩)⟩
  obtain ⟨th,near,rs,_,t⟩ := s n hn
  obtain ⟨sq,d⟩ := hQ n
  have p := h.old.pri n
  have e := p.same.2.2.2.2.2.2.2.2.1
  have sd := rs.trans d
  have big : 4*tol (c n).P.B ≤ (R n).s := by rw [e,sd];exact (r n hn).1
  have hh : Setup (c n).P (R n) :=
    ⟨density h n,by rw [e]; exact hB,by rw [e,p.same.2.2.2.2.2.2.1];exact h₀,big,near⟩
  refine ⟨by rw [e] at near;exact near,sd,admit hh ?_ ?_ ?_ ?_ t, ?_, ?_, fun x low => ?_⟩
  · rw [p.same.2.2.2.2.2.2.1];exact hX.pos.1
  · rw [p.same.2.2.2.2.2.2.2.1];exact hX.pos.2.1
  · rw [p.same.2.2.1];exact hX.g11.1
  · rw [sd];exact (r n hn).2
  · intro k l _ _ _ _
    exact even _ _ _
  · have v := vdiff (P := (c n).P) sq near rs (rs ▸ big)
    rw [d,e] at v
    exact v.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have a := hX.pos.2.2.2.2.2.2.2.1
    have g := fee_le (p.std.1.trans (mul_le_of_le_one_right a.le p.c11.small)) near big
    rw [sd,p.same.1] at g
    exact lower_mono (sub_le_sub_left
      (g.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) x)
      (pad th p.c11.toPotOkM _ low)

#print axioms frame
end FH.W8
