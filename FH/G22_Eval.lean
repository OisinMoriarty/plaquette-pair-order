import FH.G22_Form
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

def val (c : Case) (w : Wit) (fl : FreeList) (j : ℕ) (a : Ix → Vec) :=
  form (watch c w) fl (boardN j) (blocks w.Q j) a / stock c

def test (c : Case) (w : Wit) (fl : FreeList) (j : ℕ) (p : Vec → Vec) :=
  val c w fl j (p ∘ corner j)

theorem val_linear (c : Case) (w : Wit) (fl : FreeList) (j : ℕ) (a b : Ix → Vec) (t : ℝ) :
    val c w fl j (fun i => t • a i + b i) = t*val c w fl j a + val c w fl j b := by
  rw [val,form_linear,val,val];ring

theorem test_linear (c : Case) (w : Wit) (fl : FreeList) (j : ℕ) (p q : Vec → Vec) (t : ℝ) :
    test c w fl j (fun x => t • p x + q x) = t*test c w fl j p + test c w fl j q :=
  val_linear c w fl j (p ∘ corner j) (q ∘ corner j) t

theorem Budget.bound (h : Budget c w fl j Z) {a : Ix → Vec} (e : 0 ≤ t)
    (p : ∀ i ∈ boardN j, ∀ o, |a i o| ≤ t) :
    |val c w fl j a| ≤ 3*t*Z := by
  rw [val,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive,mul_assoc (3*t)]
  exact form_le e p h.full

theorem Budget.diff (h : Budget c w fl j Z) {a b : Ix → Vec} (e : 0 ≤ t)
    (p : ∀ i ∈ boardN j, ∀ o, |a i o-b i o| ≤ t) :
    |val c w fl j a - val c w fl j b| ≤ 3*t*Z := by
  have v := h.bound (a:=fun i => a i - b i) e p
  rwa [val,form_sub,sub_div] at v

#print axioms Budget.diff
end FH.G22
