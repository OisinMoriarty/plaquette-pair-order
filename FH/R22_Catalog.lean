import FH.R22_Control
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
abbrev Entry := Pos × Ix

def side (D : ℝ) := ⌈3*D⌉₊
def allBoxes (Q : Box) (D : ℝ) : Finset Entry :=
  let m := side D
  grid (Q.x1,Q.x2,⌊Q.t0⌋) m m m ×ˢ
    (Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m))

def boxOf (i : Entry) := brick i.1 i.2.1 i.2.2.1 (max 1 i.2.2.2) (by omega)

theorem box_card (Q : Box) (h : 1 ≤ D) :
    ((allBoxes Q D).card:ℝ) ≤ Real.exp (24*D) := by
  have h1 := zero_lt_one.trans_le h
  have n : (side D:ℝ) ≤ 4*D :=
    (Nat.ceil_lt_add_one (show 0 ≤ 3*D by positivity)).le.trans (by linarith)
  have p : (side D:ℝ) ≤ Real.exp (4*D) := n.trans (by linarith [Real.add_one_le_exp (4*D)])
  simp only [allBoxes,Finset.card_product,grid_card,Finset.card_range,Nat.cast_mul]
  rw [show 24*D = (6:ℕ)*(4*D) by norm_num;ring,Real.exp_nat_mul]
  exact (le_of_eq (by ring : _ = (side D:ℝ)^6)).trans (pow_le_pow_left₀ (by positivity) p 6)

theorem shelves (h : Series rk cs ws es n U Z) :
    Library cs (fun m => allBoxes (ws m).Q (cs m).D) := by
  refine ⟨24,?_⟩
  filter_upwards [h.data.top.eventually_ge_atTop 1] with m d
  exact box_card _ d

#print axioms shelves
end FH.R22
