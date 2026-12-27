import FH.S22_Guard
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

theorem closed_face (P : ℝ → Prop) :
    IsClosed {x : ℝ | ∀ y, P y → x ≤ y} := by
  have e : {x : ℝ | ∀ y, P y → x ≤ y} = ⋂ y : Subtype P, Set.Iic y.val := by
    ext x;simp
  rw [e]
  exact isClosed_iInter fun _ => isClosed_Iic

def face (c : Case) (w : Wit) (ξ η A ε : ℝ) (i : Address) (y : ℝ) :=
  ∀ f J, R22.Complete c w f J ε → Decay J ξ η A → statistic c w f i ≤ y

theorem guard_meas (c : Case) (w : Wit) (ξ η A ε : ℝ) (k : ℕ) (ev : Fin k → FreeEvent) :
    MeasurableSet {ts : Fin k → ℝ | Guard c w ξ η A ε ⟨k,ts,ev⟩} := by
  have z : {ts : Fin k → ℝ | Guard c w ξ η A ε ⟨k,ts,ev⟩} =
      ⋂ i, (fun ts => statistic c w ⟨k,ts,ev⟩ i) ⁻¹' {x : ℝ | ∀ y,
        face c w ξ η A ε i y → x ≤ y} := by
    ext ts
    rw [Set.mem_iInter]
    rfl
  rw [z]
  exact MeasurableSet.iInter fun i => (statistic_meas c w i k ev)
    (closed_face (face c w ξ η A ε i)).measurableSet

def masked (rk : RankRule) (c : Case) (w : Wit) (ξ η A ε : ℝ) (n : ℕ)
    (h : MHist) (V : Box) :=
  if Guard c w ξ η A ε h.fl then front rk c n h V else 0

#print axioms guard_meas
end FH.S22
