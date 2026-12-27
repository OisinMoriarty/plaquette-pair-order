/-
C.11 comparison on arbitrary subboxes of the fundamental domain. Adapted from HX_WZT.IncL.tb, paying at most one global prefix difference per piece. Marker values are used only on the empty list.
-/
import FH.DT_AreaSplit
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {C cμ : ℝ} {Ψ : FHG.MPot}

def PrefixOn (z : State) (m : ℕ) (Φ : FHG.MPot) (C : ℝ) : Prop :=
  FHGR.U.PotOkM z.P.ε₀ Φ ∧ ∃ d : ℝ, (m:ℝ)^3 * d ≤ C ∧
  ∃ b : Finset Cell → ℝ, (∀ X h, |Φ X h [] - z.Φ X h| ≤ b X) ∧
  ∀ (u : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, u ∈ X) →
    ∑ X ∈ T, (1 + (cdiam X : ℝ)) ^ 6 * b X ≤ d

theorem meets_torus (hm : 2 ≤ m) (D : Dv I B (FHG.tbox m m) S)
    {i : ι} (hi : i ∈ I) {u : Cell} (h : cm (B i) u) : u ∈ FHG.tcells m m := by
  obtain ⟨hs,ht,hu⟩ := D.sub i hi
  obtain ⟨cx,ct,cu⟩ := h
  refine Finset.mem_product.2 ⟨hs cx,Finset.mem_Ico.2 ⟨?_,?_⟩⟩
  · have v : (0:ℝ) < u.2 + 1 := ht.trans_lt ct
    have : (0:ℤ) < u.2 + 1 := by exact_mod_cast v
    omega
  · rw [tlen hm] at hu
    exact_mod_cast cu.trans_le hu

set_option maxHeartbeats 420000 in
theorem prefix_subbox (hm : 2 ≤ m) (D : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m Φ C)
    {i : ι} (hi : i ∈ I) (x : History) :
    FHG.PhiOnM Φ (B i) .open_ [] x ≤ FHG.PhiOnM Ψ (B i) .open_ [] x + C := by
  obtain ⟨h1,d,hd,b,c1,c2⟩ := pf
  have h2 := hu.2
  have b0 : ∀ X, 0 ≤ b X := fun X => (abs_nonneg _).trans (c1 X x)
  obtain ⟨s1,s2⟩ := FH.HX.Sh.supp_sum b0 c2 (FHG.tcells m m)
  have ct : ((FHG.tcells m m).card : ℝ) = (m:ℝ)^3 := by
    simp [FHG.tcells,FHG.tbox,Box.sites]
    ring
  rw [ct] at s2
  refine sub_le_iff_le_add'.1 ((le_abs_self _).trans ?_)
  rw [phi_eq,phi_eq,← (sl_sum h1.toPotOkM _ _ _ _).tsum_sub (sl_sum h2.toPotOkM _ _ _ _)]
  have key : ∀ X, |(if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ x) (mk .open_) -
      (if sl (B i) .open_ X then (1 : ℝ) else 0) * Ψ X (hs .open_ x) (mk .open_)| ≤
        if ∃ u ∈ FHG.tcells m m, u ∈ X then b X else 0 := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | hx
    · rw [h1.empty,h2.empty]
      simp only [mul_zero,sub_zero,abs_zero]
      split_ifs
      exacts [b0 _,le_rfl]
    by_cases h : sl (B i) .open_ X
    · obtain ⟨u,ux,cm⟩ := sl_cells h hx
      have t : ∃ v ∈ FHG.tcells m m, v ∈ X := ⟨u,meets_torus hm D hi cm,ux⟩
      rw [if_pos h,one_mul,one_mul,if_pos t]
      have a := c1 X x
      rw [hu.1] at a
      exact a
    · rw [if_neg h,zero_mul,zero_mul,sub_zero,abs_zero]
      split_ifs
      exacts [b0 X,le_rfl]
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key s1
  have a := norm_tsum_le_tsum_norm (f := fun X =>
    (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ x) (mk .open_) -
      (if sl (B i) .open_ X then (1 : ℝ) else 0) * Ψ X (hs .open_ x) (mk .open_))
      (by simpa only [Real.norm_eq_abs] using sd)
  simp only [Real.norm_eq_abs] at a
  exact a.trans ((sd.tsum_le_tsum key s1).trans (s2.trans hd))

theorem prefix_cap (hm : 2 ≤ m) (D : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m Φ C) {i : ι} (hi : i ∈ I)
    {x : ℝ} (h : openSup z str (B i) b ≤ (x : EReal)) :
    SC z.P 0 b Φ (B i) (Unrestricted str (B i)) ≤ er (Real.exp (C+x)) := by
  rw [← er_exp]
  refine iSup₂_le fun lam hl => ?_
  refine (Zo_tail z.P 0 b (prefix_subbox hm D hu pf hi) lam).trans (mul_le_mul_left' ?_ _)
  rw [← zfree_zo hu]
  exact FH.K.up_iff.1 ((le_iSup₂ (f := fun lam (_ : Unrestricted str (B i) lam) =>
    logZ (Zfree z b .open_ (B i) lam)) lam hl).trans h)

end Partition
end FH.DT
#print axioms FH.DT.Partition.prefix_cap

