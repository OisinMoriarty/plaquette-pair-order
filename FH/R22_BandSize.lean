import FH.R22_Bands
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def strip (j : ℕ) (d δ : ℝ) (o : Fin 3) :=
  (boardN j).filter fun i => |corner j i o - d| ≤ 5*δ

theorem strip_mem :
    i ∈ strip j d δ o ↔ i ∈ boardN j ∧ |corner j i o-d| ≤ 5*δ :=
  Finset.mem_filter

theorem strip_card (o : Fin 3) (j : ℕ) (d δ : ℝ) :
    (strip j d δ o).card ≤ (lane j d (5*δ)).card * (2^j)^2 := by
  let m := Finset.range (2^j)
  let l := lane j d (5*δ)
  have b : boardN j = m ×ˢ (m ×ˢ m) := by rw [boardN,cells,V22.count]
  have s (i) (h : i ∈ strip j d δ o) : i.1 ∈ m ∧ i.2.1 ∈ m ∧ i.2.2 ∈ m := by
    simpa only [b,Finset.mem_product] using (strip_mem.mp h).1
  fin_cases o
  · have y : strip j d δ 0 ⊆ l ×ˢ (m ×ˢ m) := by
      intro i h
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(s i h).1,(strip_mem.mp h).2⟩,
        Finset.mem_product.mpr (s i h).2⟩
    simpa [l,m,pow_two] using Finset.card_le_card y
  · have y : strip j d δ 1 ⊆ m ×ˢ (l ×ˢ m) := by
      intro i h
      exact Finset.mem_product.mpr ⟨(s i h).1,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨(s i h).2.1,(strip_mem.mp h).2⟩,(s i h).2.2⟩⟩
    simpa [l,m,pow_two,mul_assoc,mul_comm,mul_left_comm] using Finset.card_le_card y
  · have y : strip j d δ 2 ⊆ m ×ˢ (m ×ˢ l) := by
      intro i h
      exact Finset.mem_product.mpr ⟨(s i h).1,Finset.mem_product.mpr
        ⟨(s i h).2.1,Finset.mem_filter.mpr ⟨(s i h).2.2,(strip_mem.mp h).2⟩⟩⟩
    simpa [l,m,pow_two,mul_assoc,mul_comm,mul_left_comm] using Finset.card_le_card y

#print axioms strip_card
end FH.R22
