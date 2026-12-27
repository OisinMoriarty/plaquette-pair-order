/-
Multiscale energy moments from the physical pressure bound. No checkerboard input.
-/
import FH.DT_VolumeLaw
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
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
variable {rk : RankRule} {X : Fixd} {Cp : ℝ}

def EnergyLaw (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C > 0, ∃ m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ (m : ℕ) [NeZero m], m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ t ∈ Set.Ico 0 (Net.dt m (Net.binsT m)),
      Net.Energy S.P (Ψ S) m C t


theorem energy_of_volume (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hz : VolumeLaw A G14 P₀ c (tor Φp)) : EnergyLaw A G14 P₀ c (tor Φp) := by
  obtain ⟨C,K,M,z⟩ := hz
  obtain ⟨Cpx,m₀,p⟩ := pf
  let r := 1/(4*(|K|+1))
  have hr : 0 < r := by unfold r; positivity
  have u : 2*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [abs_nonneg K]
  have hK : 4*K*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [le_abs_self K]
  let H := |actC P₀ c| + |c.Mp|
  have hH : 0 ≤ H := by unfold H; positivity
  let E := max (max 512 (Net.smallFee H 8))
    (max (8000/r) (Net.rich C H r +25))
  have v : max (max 512 (Net.smallFee H 8))
    (max (8000/r) (Net.rich C H r +25)) ≤ E := le_rfl
  simp only [max_le_iff] at v
  refine ⟨E,lt_of_lt_of_le (by positivity) v.1.1,max M m₀,?_⟩
  intro S D hs pr t m _ h hd hl a ha
  obtain ⟨hM,h₀⟩ := max_le_iff.1 h
  have pt := (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM
  have ms : MeasT (tor Φp S) m := tor_meas pt
  have af : Net.Fuel S.P (tor Φp S) m H := torus_fuel hd (NeZero.pos m) hs pr pt
  have law := z S D hs pr t m hM hd hl a ha
  have s := hs.exp.σpos
  refine ⟨Net.outer S.P m (Net.binsT m) a, fun _ _ _ => Net.outer_bound _ _ _ _ _ _, ?_⟩
  · intro i hi
    rcases le_total 8 i with big|little
    · exact (law i big hi).moment hd ha s ms hr u hK hi hH af v.2.1 v.2.2
    · refine Net.Budget.moment s (Net.seen_outer _ _ _ _ _) Net.outer_nn
        (by norm_num : (0:ℝ)<512) (af.tiny s hi hH little ?_) v.1.1 v.1.2
      exact fun h => Finset.sup'_le _ _ (fun q _ => Net.tiny_cost hs.d1.nu _ _ _ q)

end FH.DT
#print axioms FH.DT.energy_of_volume

