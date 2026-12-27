import FH.G22_Kin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

def tag (z : Ix × Ix) (o : Fin 3) := index z.2 o+3-2*index z.1 o

def code (z : Ix × Ix) : Ix × Ix := (z.1,tag z 0,tag z 1,tag z 2)

theorem tag_eq {z : Ix × Ix} (o : Fin 3) : index (code z).2 o = tag z o := by
  fin_cases o <;> rfl

theorem card_cells (n : ℕ) : (cells n).card = (n+1)^3 := by
  simp only [cells,Finset.card_product,Finset.card_range]
  ring

theorem card_board (j : ℕ) : (boardN j).card = (2^j)^3 := by rw [boardN,card_cells,V22.count]

theorem layer_card (h : panel Q j) (u : panel Q (j+1)) :
    ((layer Q j).card:ℝ) ≤ (7*2^j:ℝ)^3 := by
  have a : Set.MapsTo code (layer Q j) (↑(boardN j ×ˢ cells 6 : Finset (Ix × Ix))) := by
    intro z hz
    have b (o : Fin 3) : tag z o ≤ 6 := by
      have := related h u hz o
      unfold tag;omega
    change code z ∈ boardN j ×ˢ cells 6
    exact Finset.mem_product.mpr ⟨(pairs_mem.mp hz).1.1,(cell_mem (i:=(code z).2) (n:=6)).mpr ⟨b 0,b 1,b 2⟩⟩
  have b : Set.InjOn code (layer Q j) := by
    intro x hx y hy e
    have k : x.1 = y.1 := by simpa only [code] using congrArg Prod.fst e
    have v (o : Fin 3) : index x.2 o = index y.2 o := by
      have p := related h u hx o
      have q := related h u hy o
      have z := congrArg (fun w : Ix × Ix => index w.2 o) e
      change index (code x).2 o = index (code y).2 o at z
      rw [tag_eq,tag_eq,tag,tag,k] at z
      rw [k] at p
      omega
    exact Prod.ext k (Prod.ext (v 0) (Prod.ext (v 1) (v 2)))
  have g := Finset.card_le_card_of_injOn code a b
  rw [Finset.card_product,card_board,card_cells,
    show (2^j)^3 * (6+1)^3 = (7*2^j:ℕ)^3 by ring] at g
  exact_mod_cast g

#print axioms layer_card
end FH.G22
