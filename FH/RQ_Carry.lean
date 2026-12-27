/-
Transport from the retained model `keep M S` to M at the retained histories.
`fibre_carry`: a property of jets which holds for all fibres of the stage potential on
`keep M S` holds for those of the original potential at every ω ∈ S.
-/
import FH.RQ_Keep
import FH.C86Z_Induction
open MeasureTheory FH.C
noncomputable section
namespace RQ
open FH Classical FH.C86Z FH.W13 FH.RiskH.NP.Part
variable {M : PM} {α : Type} [Fintype α] {S : Set M.Hist} {F : Fam M 0} {E : M.Ext → Prop}

theorem carry (v : Cover M 0 S E) (W : InnerJ α M) (H : FamJ α F) (c : Cst) (R₀ : ℝ) (k : ℕ)
    (p : Pack α (keep M S) → Prop) (h : p ⟨stage c R₀ (fam S F) k,stageJ (resW S W) c R₀ (resF S H) k⟩) :
    p (resS S ⟨stage c R₀ F k,stageJ W c R₀ H k⟩) := (stages v W H c R₀ k) ▸ h

theorem fibre_carry (v : Cover M 0 S E) (W : InnerJ α M) (H : FamJ α F) (c : Cst) (R₀ : ℝ) (k : ℕ) (Φ : Jet α → Prop)
    (h : ∀ pk (ω : S) (G : ML M), Φ (fibre (stageJ (resW S W) c R₀ (resF S H) k).pot pk ω G)) :
    ∀ (pk : (stage c R₀ F k).1.ι → Prop), ∀ ω ∈ S, ∀ G, Φ (fibre (stageJ W c R₀ H k).pot pk ω G) := by
  intro pk ω hω G
  exact carry v W H c R₀ k (fun x => ∀ pk (ω : S) (G : ML M), Φ (fibre x.2.pot pk ω G)) h pk ⟨ω,hω⟩ G
end RQ
#print axioms RQ.fibre_carry
