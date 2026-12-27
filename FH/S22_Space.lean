import FH.P12_Include
import FH.S22_Bound
import FH.BP_Room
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

def phys (X₀ : V3) : Vec := ![X₀.1,X₀.2.1,X₀.2.2]
def Within (Q : Box) (X₀ : V3) (r : ℝ) :=
  ∀ o, phys X₀ o - r ≤ low Q o ∧ high Q o ≤ phys X₀ o + r

theorem ext_axis (h : H22.Thick Q) (o : Fin 3) : H22.Axis Q.s (ext Q o) := by
  fin_cases o
  · exact h.left
  · exact h.right
  · exact h.clock

theorem positioned (h : Q.deep X₀ t) (ht : 0 ≤ t) (o : Fin 3) :
    low Q o ≤ phys X₀ o - t ∧ phys X₀ o + t ≤ high Q o := by
  have a := FH.BP.deep_faces ht h
  fin_cases o
  · exact a.1
  · exact a.2.1
  · exact a.2.2

theorem Within.inside (h : Within R X₀ r) (e : Q.deep X₀ t) (ht : 0 ≤ t)
    (ht' : r ≤ t) : Nested Q R := by
  intro o
  obtain ⟨l,u⟩ := positioned e ht o
  exact ⟨le_trans (by linarith) (h o).1, (h o).2.trans (by linarith)⟩

theorem protected_box (h : H22.Thick Q) (e : Q.deep X₀ (ξ*Q.s)) (hp : 0 < ξ) :
    FHE.Qs (ξ/4) (loc3 Q X₀) ⊆ FHE.Q := by
  intro y hy o
  have z := ext_pos h o
  have r := mul_le_mul_of_nonneg_left (ext_axis h o).2.2 hp.le
  obtain ⟨a,b⟩ := positioned e (mul_nonneg hp.le h.left.1.le) o
  have : ξ/4 ≤ loc3 Q X₀ o ∧ loc3 Q X₀ o ≤ 1 - ξ/4 := by
    change ξ/4 ≤ (phys X₀ o - low Q o)/ext Q o ∧ (phys X₀ o - low Q o)/ext Q o ≤ 1 - ξ/4
    rw [le_div_iff₀ z, div_le_iff₀ z]
    constructor <;> nlinarith [side_diff Q o,mul_pos hp z]
  exact ⟨by linarith [abs_lt.mp (hy o)],by linarith [abs_lt.mp (hy o)]⟩

#print axioms protected_box
end FH.S22
