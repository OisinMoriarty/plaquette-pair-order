/-
FH.Cn17_Clear. Vanishing probability of any candidate time plane meeting the tiny neighborhood of any free time or cap slot.
-/
import FH.BP_Planes
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {u C k s e : ℝ} {Q : Box} {G : Graph} {fl : FreeList} {P : Params}

theorem price_at (he : 0 < e) {D n j : ℝ} (h : 2 ≤ D) (hu : 0 < u)
    (wj : 0 ≤ j) (hj : j ≤ 2*u) (hn : n ≤ (C+300)*D^7)
    (hd : 16*(C+300)/e ≤ D) : n*(j*(8*gap D/u)) ≤ e := by
  have hg := gap_pos (show 0 < D by linarith)
  have s := mul_le_mul_of_nonneg_right hj (show 0 ≤ 8*gap D/u by positivity)
  have k : j*(8*gap D/u) ≤ 16*gap D :=
    s.trans_eq (by field_simp;ring)
  have t := pow_le_pow_right₀ (show 1 ≤ D by linarith) (show (1:ℕ) ≤ 5 by decide)
  rw [pow_one] at t
  rcases le_total n 0 with e | e
  · exact (mul_nonpos_of_nonpos_of_nonneg e (by positivity)).trans he.le
  refine (mul_le_mul hn k (by positivity) (e.trans hn)).trans ?_
  unfold gap
  field_simp
  linarith only [(div_le_iff₀ he).mp hd,mul_le_mul_of_nonneg_right t he.le]

theorem clear_at (he : 0 < e) (hB : 0 < P.B) (hu : (P.B:ℝ) ≤ u)
    (hc : Q.IsCube) (h : 2 ≤ Q.s) (cp : Cheap Q G C fl) (hd : 16*(C+300)/e ≤ Q.s)
    (ph : Phase) (z : V3) :
    Cover u (e) (fun v => Clear P Q (cand ph z u v) fl) := by
  have up : 0 < u := (Nat.cast_pos.mpr hB).trans_le hu
  have hw := gap_pos (show 0 < Q.s by linarith)
  have r := Cover.list (sources Q fl) (t:=fun t v => ∀ k ≤ 2^lastLevel P.B u,
    gap Q.s ≤ |t - tplane (cand ph z u v) (lastLevel P.B u) k|)
    (show 0 ≤ (↑(2^lastLevel P.B u+1:ℕ):ℝ)*(8*gap Q.s/u) by positivity)
    (fun t _ => one_clock up ph z _ t _ hw.le)
  exact r.raise (price_at he h up (by positivity) (max_planes hB hu) (sources_size hc h cp) hd)

#print axioms clear_at
end FH.E17
