import FH.G22_Size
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

def rim (j : ℕ) := (boardN j).filter (fun i => ¬inside (last j) i)

theorem rim_le (j : ℕ) : (rim j).card ≤ 2*(2^j)^2 := by
  let A := Finset.range (last j + 1)
  let B : Finset ℕ := {last j}
  let X := B ×ˢ (A ×ˢ A)
  let Y := A ×ˢ (B ×ˢ A)
  have s : rim j ⊆ X ∪ Y := by
    intro i hi
    simp only [rim,boardN,cells,inside,Finset.mem_filter,Finset.mem_product,
      Finset.mem_range] at hi
    simp only [X,Y,A,B,Finset.mem_union,Finset.mem_product,Finset.mem_singleton,
      Finset.mem_range]
    omega
  refine (Finset.card_le_card s).trans ((Finset.card_union_le X Y).trans ?_)
  simp only [X,Y,A,B,Finset.card_product,Finset.card_singleton,Finset.card_range,V22.count]
  exact le_of_eq (by ring)

theorem panel.block_vol (h : panel Q j) (i : Ix) :
    (blocks Q j i).vol ≤ 8*(Q.s/2^j)^3 := by
  have b := h.width i
  have d := (blocks Q j i).hlen
  rw [show 8*(Q.s/2^j)^3 = 2*(Q.s/2^j) * (2*(Q.s/2^j)) * (2*(Q.s/2^j)) by ring]
  exact mul_le_mul (mul_le_mul b.1 b.2.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans b.1))
    b.2.2 d.le (mul_self_nonneg _)

theorem panel.thin (h : panel Q j) :
    (2^j:ℝ)*(∑ i ∈ rim j, (blocks Q j i).vol) ≤ 64*Q.s^3 := by
  have d := h.volume.1
  have a : ((rim j).card:ℝ) ≤ 2*(2^j)^2 := by exact_mod_cast rim_le j
  calc
    _ ≤ (2^j:ℝ)* (∑ _i ∈ rim j, 8*(Q.s/2^j)^3) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h.block_vol i) (by positivity)
    _ = (2^j:ℝ)*((rim j).card * (8*(Q.s/2^j)^3)) := by simp
    _ ≤ (2^j:ℝ)*(2*(2^j)^2 * (8*(Q.s/2^j)^3)) := by gcongr
    _ = 16*Q.s^3 := by field_simp;ring
    _ ≤ _ := by gcongr;norm_num

#print axioms panel.thin
end FH.G22
