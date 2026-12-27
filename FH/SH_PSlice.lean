/-
  A factor-four slice above t² has total premium at most 2A/t.
-/
import FH.SH_PZone
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {r₀ s u R : ℝ} {Fl : List Flag} {F : Flag}
variable {A t : ℝ}

structure Packed (Fl : List Flag) (A : ℝ) : Prop where
  disj : Fl.Pairwise fun F H => Disjoint (Q3 F.x (16*F.r)) (Q3 H.x (16*H.r))
  coef : ∀ F ∈ Fl, F.rho ≤ 2
  zones : Zones Fl A

theorem Packed.filter (h : Packed Fl A) (p : Flag → Bool) :
    Packed (Fl.filter p) A := by
  refine ⟨h.disj.sublist List.filter_sublist,fun F hF => h.coef F (List.mem_of_mem_filter hF),?_⟩
  intro R hR
  obtain ⟨U,hu,hf⟩ := h.zones R hR
  exact ⟨U,hu,fun F hF => hf F (List.mem_of_mem_filter hF)⟩

theorem slice_single (ht : 1 ≤ t) (hr : t^2 ≤ F.r) (hρ : F.rho ≤ 2) :
    t^3 * (F.rho * F.r ^ (3/2:ℝ)) ≤ (2 * (16*F.r))^3 := by
  have pt : 0 < t := by linarith
  have pr : 0 < F.r := (sq_pos_of_pos pt).trans_le hr
  have ht' : t^3 ≤ F.r ^ (3/2:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) hr (by norm_num : (0:ℝ) ≤ 3/2))
    rw [← Real.rpow_natCast t 2,← Real.rpow_mul pt.le,← Real.rpow_natCast t 3]
    norm_num
  have e : F.r ^ (3/2:ℝ) * F.r ^ (3/2:ℝ) = F.r^3 := by
    rw [← Real.rpow_add pr,← Real.rpow_natCast F.r 3]
    norm_num
  calc t^3 * (F.rho * F.r ^ (3/2:ℝ)) ≤ t^3 * (2 * F.r ^ (3/2:ℝ)) := by gcongr
       _ ≤ F.r ^ (3/2:ℝ) * (2 * F.r ^ (3/2:ℝ)) := by gcongr
       _ = 2 * F.r^3 := by rw [← e];ring
       _ ≤ (2 * (16*F.r))^3 := by nlinarith [show 0 ≤ F.r^3 by positivity]

theorem Packed.slice (h : Packed Fl A) (ha : 0 ≤ A) (ht : 1 ≤ t)
    (hr : ∀ F ∈ Fl, t^2 ≤ F.r) (hb : ∀ F ∈ Fl, F.r ≤ 4 * t^2) :
    premium Fl ≤ 2*A/t := by
  have pt : 0 < t := by linarith
  obtain ⟨U,hU,hu⟩ := h.zones (2*t^2) (by nlinarith)
  have rp (i : Fin Fl.length) : 0 < (Fl.get i).r := (sq_pos_of_pos pt).trans_le (hr _ (Fl.get_mem i))
  have g := BR.pack (Finset.univ : Finset (Fin Fl.length)) (fun i => (Fl.get i).x)
    (fun i => 16 * (Fl.get i).r) (fun _ => 1) U (fun _ => 1)
    (fun i _ => by have := rp i;positivity)
    (fun i _ j _ hne => by
      have hdis := h.disj
      rw [List.pairwise_iff_get] at hdis
      rcases lt_or_gt_of_ne hne with h'|h'
      · exact hdis i j h'
      · exact (hdis j i h').symm)
    (fun i _ => hu _ (Fl.get_mem i) (by linarith [hb _ (Fl.get_mem i)])) (fun _ _ _ _ => le_rfl)
  simp only [one_mul,lintegral_one,Measure.restrict_apply_univ] at g
  have g' := g.trans hU
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := rp i; positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at g'
  have b : t^3 * premium Fl ≤ A * (2*t^2) := by
    rw [premium,BR.list_sum_fin,Finset.mul_sum]
    refine le_trans ?_ g'
    exact Finset.sum_le_sum fun i _ => slice_single ht (hr _ (Fl.get_mem i)) (h.coef _ (Fl.get_mem i))
  rw [le_div_iff₀ pt,← mul_le_mul_iff_right₀ (sq_pos_of_pos pt)]
  linarith

#print axioms Packed.slice
end FH.QG.SH.MF
