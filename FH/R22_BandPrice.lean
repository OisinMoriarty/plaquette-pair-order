import FH.R22_Narrow
import FH.R22_Error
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
def Library (cs : ℕ → Case) (E : ℕ → Finset τ) :=
  ∃ K, ∀ᶠ m in atTop, ((E m).card:ℝ) ≤ Real.exp (K*(cs m).D)

def scaled (c : Case) (w : Wit) (fl : FreeList) (o : Fin 3) (R : Box) :=
  (watch c w).J o R fl / M22.stock c

theorem prices (h : Series rk cs ws es n U Z) (y : Library cs E) (g : ℕ → τ → Box)
    (p : 0 < δ) (ht : 0 < t) (s : 3/2^j ≤ δ) (v : t^2*(66*δ*8) ≤ 64) (o : Fin 3) :
    ∀ᶠ w in (U : Filter Trial), ∀ i ∈ E w.1, Nested (ws w.1).Q (g w.1 i) →
      ∀ a b, Guard (ws w.1).Q (g w.1 i) δ a b →
        |scaled (cs w.1) (ws w.1) w.2 o (g w.1 i) -
          evalAt cs ws (probe δ a b o) j w| ≤ Z*(1/t) := by
  obtain ⟨K,x⟩ := y
  let I := fun n i => edge (ws n).Q (g n i) j δ
  let f := fun n i => part (ws n).Q (g n i) j
  filter_upwards [h.budget j,
    h.selected.top.eventually (h.data.top.eventually_ge_atTop 256),
    M22.uniform h.selected h.data E I f x ht (66*δ*(2^j)^3) o]
    with w u z e i m d a b v1
  have q : H22.Thick (ws w.1).Q := ⟨(h.cube w.1).1,by rw [u.dim];exact z⟩
  have a1 : 1 ≤ δ * 2^j := by linarith [(div_le_iff₀ (by positivity)).mp s]
  have y := e i m (edge_card _ _ p a1) (thin u.grid u.dim d p a1 v)
  rw [scaled,evalAt,test,val,←sub_div,abs_div,abs_of_pos u.positive,div_le_iff₀ u.positive]
  exact (v1.diff u.grid q s d _ _ _).trans y

#print axioms prices
end FH.R22
