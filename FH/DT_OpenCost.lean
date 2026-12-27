/-
Open-cube potential bounds before and after insertion of marked moves.
-/
import FH.DT_Synch
import FH.DT_Cost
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

namespace Charge
open Classical FH.BR
variable {m : ℕ} {ε B : ℝ} {Φ Ψ : MPot}

theorem inside_tcells (hm : 0 < m) {X : Finset Cell} (h : (FHG.tbox m m).inside X) :
    X ⊆ FHG.tcells m m := by
  intro z hz
  have lo : (0 : ℝ) ≤ (z.2 : ℝ) :=
    ((h z hz).2 (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl,by linarith⟩)).1
  have hi : (z.2 : ℝ) < m := by simpa only [FHG.tbox,Box.t1,if_pos hm,zero_add] using (ins_cm h hz).2.2
  refine Finset.mem_product.2 ⟨(h z hz).1,Finset.mem_Ico.2 ⟨?_,?_⟩⟩
  · exact_mod_cast lo
  · exact_mod_cast hi

theorem ct (m : ℕ) : ((FHG.tcells m m).card : ℝ) = (m:ℝ)^3 := by
  simp [FHG.tcells,FHG.tbox,Box.sites]
  ring

theorem open_support (hm : 0 < m) {f β : Finset Cell → ℝ}
    (he : f ∅ = 0) (hb : ∀ X, |f X| ≤ β X) (hi : Inc β ε) :
    Summable (fun X => if (FHG.tbox m m).inside X then f X else 0) ∧
    (∑' X, if (FHG.tbox m m).inside X then f X else 0) ≤ (m:ℝ)^3 * ε := by
  have hn (X) : 0 ≤ β X := (abs_nonneg _).trans (hb X)
  obtain ⟨s,b⟩ : Summable (hit (FHG.tcells m m) β) ∧
      ∑' X, hit (FHG.tcells m m) β X ≤ (FHG.tcells m m).card * ε :=
    supp_sum hn hi _
  have bd (X) : ‖if (FHG.tbox m m).inside X then f X else 0‖ ≤ hit (FHG.tcells m m) β X := by
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rcases X.eq_empty_or_nonempty with rfl|⟨z,hz⟩
      · rw [he,abs_zero]; exact hit_nn hn _ _
      · rw [hit,if_pos ⟨z,inside_tcells hm h hz,hz⟩]; exact hb X
    · rw [abs_zero]; exact hit_nn hn _ _
  rw [ct] at b
  have k := Summable.of_norm_bounded s bd
  exact ⟨k,(k.tsum_le_tsum (fun X => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bd X)) s).trans b⟩

theorem open_bound (hm : 0 < m) (pf : FHGR.U.PotOkM ε Φ) (h : History) :
    FHG.PhiOnM Φ (FHG.tbox m m) .open_ [] h ≤ (m:ℝ)^3 * ε := by
  obtain ⟨_,b,i⟩ := pf.norm
  exact (open_support (f := fun X => Φ X h []) hm (pf.empty h []) (fun X => b X h []) i).2

def mt (mk : Marks) : Finset Cell := (mk.map (fun p => (p.1,⌊p.2⌋))).toFinset

theorem mark_loss (hm : 0 < m) (pf : FHGR.U.PotOkM ε Φ) (pg : FH.U.PotOkM ε Ψ)
    {δ : Finset Cell → ℝ} (hd : ∀ X h, |Φ X h [] - Ψ X h []| ≤ δ X)
    (hi : Inc δ B) (mk : Marks) (h : History) :
    FHG.PhiOnM Φ (FHG.tbox m m) .open_ [] h - PhiOnM Ψ (FHG.tbox m m) .open_ mk h ≤
      (m:ℝ)^3 * B + 2 * ((mt mk).card * ε) := by
  obtain ⟨α,a,i⟩ := pf.norm
  obtain ⟨β,b,j⟩ := pg.norm
  have u := (open_support (f := fun X => Φ X h []) hm (pf.empty h []) (fun X => a X h []) i).1
  have v := (open_support (f := fun X => Ψ X h mk) hm (pg.empty h mk) (fun X => b X h mk) j).1
  have bd (X) : 0 ≤ β X := (abs_nonneg _).trans (b X h mk)
  have dd (X) : 0 ≤ δ X := (abs_nonneg _).trans (hd X h)
  obtain ⟨sd,ld⟩ : Summable (hit (FHG.tcells m m) δ) ∧
      ∑' X, hit (FHG.tcells m m) δ X ≤ (FHG.tcells m m).card * B := supp_sum dd hi _
  obtain ⟨sb,lb⟩ : Summable (hit (mt mk) β) ∧ ∑' X, hit (mt mk) β X ≤ (mt mk).card * ε :=
    supp_sum bd j _
  rw [ct] at ld
  rw [FHG.PhiOnM,PhiOnM,← u.tsum_sub v]
  refine le_trans (b := ∑' X, (hit (FHG.tcells m m) δ X + 2 * hit (mt mk) β X))
    ((u.sub v).tsum_le_tsum ?_ (sd.add (sb.mul_left 2))) ?_
  · intro X
    have z := add_nonneg (hit_nn dd (FHG.tcells m m) X) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hit_nn bd (mt mk) X))
    split_ifs with hin
    swap
    · rw [sub_zero]; exact z
    rcases X.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · rw [pf.empty,pg.empty,sub_zero]; exact z
    rw [hit,if_pos ⟨y,inside_tcells hm hin hy,hy⟩]
    have z0 := (abs_le.1 (hd X h)).2
    unfold hit
    split_ifs with hhit
    · linarith [(abs_le.1 (b X h [])).2,(abs_le.1 (b X h mk)).1]
    · have eq : Ψ X h mk = Ψ X h [] := by
        refine pg.reads _ _ _ _ _ (fun _ _ => ⟨fun _ _ => rfl,rfl⟩) ?_
        rw [List.filter_nil,List.filter_eq_nil_iff]
        intro p hp
        have u : (p.1,⌊p.2⌋) ∉ X :=
          fun e => hhit ⟨_,List.mem_toFinset.2 (List.mem_map.2 ⟨p,hp,rfl⟩),e⟩
        simp [u]
      rw [eq,mul_zero,add_zero]; exact z0
  · rw [sd.tsum_add (sb.mul_left 2),tsum_mul_left]
    exact add_le_add ld (mul_le_mul_of_nonneg_left lb (by norm_num))

end Charge
end FH.DT
#print axioms FH.DT.Charge.open_bound
#print axioms FH.DT.Charge.mark_loss
