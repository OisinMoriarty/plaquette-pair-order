/-
FH.S8_Schedule. The screened tests provide a uniform schedule
for every inherited sublist, including the endpoint barriers.
-/
import FH.S8_Arith
import FH.S8_Glue
import FH.BR_Dom
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.R7 FH.HX.Sh FH.BR

structure Schedule (P : Params) (s : ℝ) (L : List Action) : Prop where
  nd : (rawTimes L).Nodup
  gap : ((gaps (rawTimes L)).map (bill (qAp P s))).sum ≤ s^(2+P.σ)
  len : (L.length:ℝ) ≤ s^(2+3*P.σ)

def Safe (P : Params) (s : ℝ) (L : List Action) (t : ℝ) :=
  ∀ a ∈ L, qAp P s ≤ |a.t-t|

structure Thin (s b : ℝ) (R : Box) : Prop where
  lo1 : 2 ≤ R.L1
  lo2 : 2 ≤ R.L2
  dur : 1 ≤ R.len
  card : (R.sites.card:ℝ) ≤ 4*s^2
  vol : R.vol ≤ 4*b*s^2

structure Regular (S : State) (M : ℝ) : Prop where
  pot : PotOk S.P S.Φ
  meas : DR.MeasOk S.Φ
  supp : Supp S.Φ
  small : S.P.ε₀ ≤ 1
  mu : |S.P.μ| ≤ M

variable {P : Params} {s b M : ℝ} {Q R : Box} {L : List Action} {lam : Record}
    {H : ℝ≥0∞} {S : State}

theorem schedule (hc : Q.IsCube) (hw : WellFormed Q lam) (hd : lam.added = [])
    (hH : Screened P H Q.s) (h2 : test2 P (tol₀ P) Q lam) (h3 : test3 P Q lam)
    (h4 : test4 P (tol₀ P) H Q lam) :
    Schedule P Q.s lam.acts ∧
      ∀ k ≤ 2 ^ lastLevel P.B Q.s, Safe P Q.s lam.acts (tplane Q (lastLevel P.B Q.s) k) := by
  have c : lam.clock = rawTimes lam.acts := clock_eq hd
  have n := sum_KP hc.1 hw hd (lastLevel P.B Q.s)
  unfold test2 at h2
  have ne : (∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T) = lam.acts.length := by exact_mod_cast n
  rw [ne] at h2
  unfold test4 at h4
  rw [if_pos hH] at h4
  refine ⟨⟨by rw [← c]; exact h3.1.1,?_,by simpa only [tol₀,one_mul] using h2⟩,?_⟩
  · rw [← c];simpa only [bill,tol₀,one_mul] using h4
  · exact fun k hk a ha => h3.2 _ (by rw [c]; exact List.mem_map_of_mem ha) _ hk

theorem Regular.op (h : Regular S M) (hl : 1 ≤ R.len) (v : History) :
    -(3 * R.vol) ≤ PhiOn S.Φ R .open_ v := by
  classical
  obtain ⟨β,h1,h2⟩ := h.pot.norm
  have h0 : ∀ X, 0 ≤ β X := beta_nn (P := S.P) h1
  obtain ⟨sm,c⟩ := supp_sum h0 h2 (cellsOf R)
  let f := fun X => if R.inside X then S.Φ X v else 0
  have u : ∀ X, ‖f X‖ ≤ if ∃ z ∈ cellsOf R, z ∈ X then β X else 0 := by
    intro X
    unfold f
    rw [Real.norm_eq_abs]
    by_cases k : R.inside X ∧ X ≠ ∅
    · rw [if_pos k.1,if_pos (inside_cell k.1 k.2)]; exact h1 _ _
    · have t : (if R.inside X then S.Φ X v else 0) = 0 := by
        split
        · rename_i hi
          rw [show X = ∅ from by_contra (fun ne => k ⟨hi,ne⟩)]
          exact h.supp.1 _
        · rfl
      rw [t,abs_zero];split;exacts [h0 _,le_rfl]
  have su : Summable fun X => ‖f X‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) u sm
  change -(3 * R.vol) ≤ ∑' X,f X
  apply (abs_le.mp _).1
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm su).trans ((su.tsum_le_tsum u sm).trans
    (c.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) h.small).trans (cells_card hl))))

#print axioms schedule
#print axioms Regular.op
end FH.S8
