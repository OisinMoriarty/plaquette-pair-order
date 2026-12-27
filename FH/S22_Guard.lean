import FH.S22_Center
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}
variable {τ : ℝ} {Y : Fixd} {P : Params}

/- Countably many lattice sums determine a measurable envelope of the compactness
   conclusions. All real bounds valid on the limit class persist on the envelope. -/
abbrev Address := Fin 3 × ℕ × ℕ × ℕ × Finset Pos

def statistic (c : Case) (w : Wit) (fl : FreeList) (i : Address) :=
  ∑ p ∈ i.2.2.2.2, (bulk (watch c w) i.1 (i.2.1+1) i.2.2.1 (i.2.2.2.1+1) fl p / unit c)^2

theorem statistic_meas (c : Case) (w : Wit) (i : Address) :
    RealFM (fun fl => statistic c w fl i) := by
  rcases i with ⟨o,d,a,b,S⟩
  intro n ev
  simp only [statistic,reading _ _ _ (Nat.succ_pos d) a (Nat.succ_pos b)]
  refine Finset.measurable_sum _ fun p _ => ?_
  exact ((measurable_const.mul ((watch c w).intJ o _ n ev)).div_const _).pow_const _

def Guard (c : Case) (w : Wit) (ξ η A ε : ℝ) (fl : FreeList) : Prop :=
  ∀ i : Address, ∀ y : ℝ,
    (∀ f J, R22.Complete c w f J ε → Decay J ξ η A → statistic c w f i ≤ y) →
    statistic c w fl i ≤ y

theorem guard (h : R22.Complete c w fl J ε) (e : Decay J ξ η A) :
    Guard c w ξ η A ε fl := fun _ _ f => f fl J h e

#print axioms statistic_meas
end FH.S22
