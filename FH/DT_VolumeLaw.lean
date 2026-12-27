/-
Uniform bound on physical box probes from the periodic prefix and open cube pressure bounds.
-/
import FH.DT_Vertical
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


def VolumeLaw (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C K : ℝ, ∃ m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ (m : ℕ) [NeZero m], m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ t ∈ Set.Ico 0 (Net.dt m (Net.binsT m)), ∀ i, 8 ≤ i → i ≤ Nat.log 2 m →
      Net.VolumePressure S.P (Ψ S) m i C K t

theorem volume_law (sup : Partition.Supplies A G14 P₀ c Φp) : VolumeLaw A G14 P₀ c (tor Φp) := by
  obtain ⟨H,qv,e,hq,he,h0,m₀,s⟩ := sup
  refine ⟨Oct.cvol P₀.τ H e P₀.σ,Oct.kvol P₀.τ H qv e,m₀,?_⟩
  intro S D hs pri tr m _ hm0 hd hl t ht i lo hi
  have m2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd (NeZero.pos _) hd)
  have su := s S D hs pri tr m hm0 hd (NeZero.pos _) hl
  rw [← hs.same.τ,← hs.same.σ]
  exact Oct.volume_of_grid hd m2 su h0 hs.exp.σpos hq he lo hi ht
    (fun q c α hα j => Oct.test_grid m2 (Oct.spatial_frame hi) (Oct.temporal_frame hi ht)
      (FH.KQ.st_nu hs.toStateOk) hα q j)

end FH.DT
#print axioms FH.DT.volume_law

