/-
  Summing the disjoint flag reserves costs at most a constant times total seam area, with no logarithm.
-/
import FH.SH_PSlice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {r₀ s u R : ℝ} {Fl : List Flag} {F : Flag}
open FH.F8
variable {A t : ℝ}

theorem Packed.bound (ha : 0 ≤ A) (n : ℕ) (h : Packed Fl A) (ht : 1 ≤ t)
    (hr : ∀ F ∈ Fl, t^2 ≤ F.r) (hb : ∀ F ∈ Fl, F.r ≤ 4^n * t^2) :
    premium Fl ≤ 4*A/t := by
  classical
  have pt : 0 < t := by linarith
  induction n generalizing Fl t with
  | zero =>
    refine (h.slice ha ht hr (fun F hF => ?_)).trans
      (div_le_div_of_nonneg_right (by linarith) pt.le)
    have := hb F hF
    rw [pow_zero] at this
    nlinarith
  | succ n ih =>
    let p (F : Flag) := decide (F.r ≤ 4*t^2)
    have he : premium Fl = premium (Fl.filter p) + premium (Fl.filter fun F => !p F) := by
      unfold premium
      rw [← List.sum_append,← List.map_append]
      exact ((List.filter_append_perm p Fl).map _).sum_eq.symm
    have low := (h.filter p).slice ha ht (fun F hF => hr F (List.mem_of_mem_filter hF))
      (fun _ hF => of_decide_eq_true (List.mem_filter.1 hF).2)
    have high : premium (Fl.filter fun F => !p F) ≤ 4*A/(2*t) := by
      apply ih (h.filter _) (by linarith)
      all_goals try positivity
      · intro F hF
        have hq : ¬F.r ≤ 4*t^2 := by simpa [p] using (List.mem_filter.1 hF).2
        linarith
      · intro F hF
        have := hb F (List.mem_of_mem_filter hF)
        rw [pow_succ] at this
        linarith
    rw [he]
    refine (add_le_add low high).trans_eq ?_
    field_simp
    ring

theorem discard_pay (D : Dv I B Q S) (hk : 1 ≤ P.K) (hu : 0 < u)
    (hB : ∀ i ∈ I, Block (B i) u) (hf : FlagsOk P r₀ s Q Fl) (hr : 1 ≤ r₀) (hs : 1 ≤ s)
    (hδ : 0 ≤ P.δ) :
    premium (lost P u I B Fl) ≤ 4 * packC P * (Q.vol/u) := by
  have hl := lost_ok hf I B u
  have hc : s ^ (-P.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr hδ)
  have h : Packed (lost P u I B Fl) (packC P * (Q.vol/u)) :=
    ⟨hl.disj,fun F hF => by linarith [(hl.coef F hF).2],discard_zones D hk hu hB hf hr⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s / P.K) (by norm_num : (1:ℝ) < 4)
  have hb : ∀ F ∈ lost P u I B Fl, F.r ≤ 4^n * (1:ℝ)^2 := fun F hF =>
    by simpa using ((hl.scale F hF).2.trans hn.le)
  have t := h.bound (mul_nonneg (packC_nn P) (div_nonneg (volume_nn Q) hu.le)) n le_rfl
    (fun F hF => by simpa using hr.trans (hl.scale F hF).1) hb
  simpa only [div_one,mul_assoc] using t

theorem packed_division (D : Dv I B Q S) (hk : 1 ≤ P.K) (hu : 0 < u)
    (hB : ∀ i ∈ I, Block (B i) u) (hf : FlagsOk P r₀ s Q Fl) (hr : 256 ≤ r₀) (hs : 1 ≤ s)
    (hδ : 0 ≤ P.δ) :
    Retain I B Fl (saved P u B Fl) (4 * packC P * (Q.vol/u)) := by
  have h := retain D P u (fun F hF => hr.trans (hf.scale F hF).1)
  exact ⟨h.large,h.sub,h.pay.trans (add_le_add_right
    (discard_pay D hk hu hB hf (by linarith) hs hδ) _)⟩

#print axioms Packed.bound
#print axioms discard_pay
#print axioms packed_division
end FH.QG.SH.MF
