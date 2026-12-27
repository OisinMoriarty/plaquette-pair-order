/-
V84K_C3Int. **`K9.C3Int` PROVED** in the region: the discrete term of (H19) is the mean of `K9.T3`, and `T3` is integrable.
* `t3_law`     one bin, any family with integrable effective jets (`V84KF.con_law`, `V84Z.third_terms`);
* `c3int_of`   from `V84KC.In3`; `c3int` the form `RegionalH C3Int 1`, `c3int_at` the form `NeedAt C3Int`.
-/
import FH.V84K_C3
import FH.K9_List

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KC
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84Z FH.V84KW
open FH.Q84.Need (cutO cutV)

theorem p3_shape {d M : ℕ} [NeZero d] {E : Type} [Fintype E] (f : HI.Site d → ℝ) (i : E) (k : Fin M) : V84Z.Shape (p3 (d := d) f i k) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **one bin** -/
theorem t3_law {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ}
    {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} (hD : D.Good) (h₂ : 2 ≤ d)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (l : Link d → E) (m : ℕ) (s s' : Bool) (k' : Fin (m^2))
    (hi : FH.V84Z.EffInt b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k') (u3_mem J m s s' k')) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N)
    (e : Link d) :
    con (p3 (f e) (l e) k') ![0,-(o e:ℂ),1,-(o e:ℂ)] (eb b ε P hor d J c R₀ ρ τ N m (u3 J m s s' k') (u3_mem J m s s' k')) /
        (Interface.Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, K9.T3 b ε P hor J c R₀ N ρ τ f o l m s s' k' e γ ∂Interface.law b ε P hor d J c R₀ N ∧
    Integrable (K9.T3 b ε P hor J c R₀ N ρ τ f o l m s s' k' e) (Interface.law b ε P hor d J c R₀ N) := by
  have L := V84KF.con_law b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k') (u3_mem J m s s' k')) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) hD h₂ N hi hZ (p3 (f e) (l e) k') ![0,-(o e:ℂ),1,-(o e:ℂ)]
  have T (γ : HB d J) := V84Z.third_terms (p3_shape (f e) (l e) k') (V84Z.dens d J (Readout.sample (u3 J m s s' k') (u3_mem J m s s' k')) γ)
    (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k') (u3_mem J m s s' k'))
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) rfl (-(o e:ℂ)) (-(o e:ℂ))
  exact ⟨L.1.trans (integral_congr_ae (ae_of_all _ T)), L.2.congr (ae_of_all _ T)⟩

theorem c3int_of {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {h₂ : 2 ≤ d}
    (hD : D.Good) (i : In3 b ε P hor d J c R₀ N h₂) (B) (g : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs) :
    K9.C3Int b ε P hor d J c R₀ N h₂ B g o cs := by
  have key (m : ℕ) (s s' : Bool) (k : Fin (m^2)) (e : Link d) := t3_law (ρ := FH.W17.ro3 b ε hor d h₂) (τ := FH.W17.ve3 b ε hor d h₂)
    hD h₂ i.zeff g o (fun e => (2,e)) m s s' k (i.eff m _ (u3_mem J m s s' k)) e
  refine ⟨fun m s s' k e => (key m s s' k e).2, fun m => ?_⟩
  unfold disc3
  congr 1
  funext s s'
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => (key m s s' k e).1

theorem c3int {D : Local} (hD : D.Good) : RegionalH (K9.C3Int (D := D)) fun _ _ => 1 := by
  intro K hK c hc A hA
  obtain ⟨R₁,-,I⟩ := in3 hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    c3int_of hD (I R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂) _ g o cs⟩

theorem c3int_at [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool} (hD : D.Good) :
    NeedAt rk b cst hor (K9.C3Int (D := D)) := needAt_ofH hD (c3int hD)
end FH.V84KC
#print axioms FH.V84KC.c3int
#print axioms FH.V84KC.c3int_at
