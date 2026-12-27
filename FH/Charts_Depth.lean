/-
A retained marker leaves a half-cell of slack in every coordinate. This
gives the full required depth for its lifted ordinary node, also at
integer times and for the station at the seam.
-/
import FH.Charts_Lift
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

def Live (m : MkB d J) := m.isEd = false

theorem ps_near (x : Pl d) (j : Fin J) :
    dP d J (pos (MkB.ps x j).cell) (rawPoint x (j:ℕ)) ≤ 1/2 := by
  obtain ⟨k,hk⟩ := emod_lift J ((j:ℕ)-1)
  have he : (((tj J ((j:ℕ)-1)).val):ℝ) = ((j:ℕ):ℝ)-1+J*(k:ℝ) := by
    push_cast at hk;exact hk
  simp only [dP,pos,MkB.cell,rawPoint,Option.some.injEq,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,if_false,if_true,add_zero,sub_self]
  refine max_le ((cdf_le dpos _).trans (by norm_num))
    (max_le ((cdf_le dpos _).trans (by norm_num)) ((cdf_min dpos _ k).trans ?_))
  rw [he,abs_le]
  constructor <;> linarith

theorem placed (Q : Box) (h : Live m) (hd : Q.s/6 ≤ dep Q m.cell) :
    Q.gdeep (FHG.pt (lift Q m)) (Q.s/6) ∧
    dP d J (FHG.pt (lift Q m)) (pos m.cell) ≤ 1/2 := by
  have he : ∃ u, FHG.pt (lift Q m) = center Q d J u ∧ dP d J (pos m.cell) u ≤ 1/2 := by
    cases m with
    | ed => contradiction
    | ps x j => exact ⟨_,up_ps Q x j,ps_near x j⟩
    | un x t a b s =>
      refine ⟨_,up_un Q x t a b s,?_⟩
      obtain ⟨h₁,h₂,h₃⟩ := cellR_t (J:=J) x t.2.1 t.2.2
      simp only [dP,MkB.cell,rawPoint,h₁,h₂,sub_self]
      exact max_le ((cdf_le dpos _).trans (by norm_num))
        (max_le ((cdf_le dpos _).trans (by norm_num)) ((cdf_le dpos _).trans h₃))
  obtain ⟨u,hu,hp⟩ := he
  rw [hu]
  refine ⟨deep (of_near hp hd),(dP_tri _ u _).trans ?_⟩
  rw [dP_symm u (pos m.cell)]
  linarith [center_zero Q d J u]

theorem inside_site {p n : ℤ} {L : ℕ} (hl : (n:ℝ) - 1/2 ≤ p)
    (hu : (p:ℝ) ≤ n + (L:ℝ) - 1/2) : n ≤ p ∧ p < n + (L:ℤ) := by
  have h₁ : (n:ℝ) < p + 1 := by linarith
  have h₂ : (p:ℝ) < n + (L:ℝ) := by linarith
  have hh : n < p + 1 := by exact_mod_cast h₁
  exact ⟨by omega,by exact_mod_cast h₂⟩

omit [NeZero d] [NeZero J] in
theorem deep_in {u : FHG.Node} (hd : V.1.gdeep (FHG.pt u) (V.1.s/6)) : u.In V.1 := by
  have hp : 0 < V.1.s/6 := by linarith [V.2.2.1]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hd (show ((u.site.1:ℝ),(u.site.2:ℝ),u.time-V.1.s/6) ∈
    FHG.Q3 (FHG.pt u) (V.1.s/6) by simp [FHG.Q3,FHG.pt,abs_of_pos hp,hp.le])
  have h₆ := (hd (show ((u.site.1:ℝ),(u.site.2:ℝ),u.time+V.1.s/6) ∈
    FHG.Q3 (FHG.pt u) (V.1.s/6) by simp [FHG.Q3,FHG.pt,abs_of_pos hp,hp.le])).2.2.2.2.2
  refine ⟨?_,by linarith,by linarith⟩
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]
  exact ⟨inside_site h₁ h₂,inside_site h₃ h₄⟩

end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.placed
#print axioms FH.RiskH.Charts.deep_in

