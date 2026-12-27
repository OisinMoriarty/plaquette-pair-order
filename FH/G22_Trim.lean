import FH.G22_Zone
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

def trimmed (j : ℕ) (a : Ix → Vec) (i : Ix) : Vec := if inside (last j) i then a i else 0

theorem form_outer (H : Observer) (fl : FreeList) (Q : Box) (j : ℕ) (a : Ix → Vec) :
    form H fl (boardN j) (blocks Q j) a -
      form H fl (boardN j) (blocks Q j) (trimmed j a) =
    form H fl (rim j) (blocks Q j) a := by
  rw [←form_sub,form,form]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [rim,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : inside (last j) i <;> simp [trimmed,h]

theorem Budget.trim (h : Budget c w fl j Z) {a : Ix → Vec}
    (e : 0 ≤ K) (p : ∀ i ∈ boardN j, ∀ o, |a i o| ≤ K) :
    |val c w fl j a - val c w fl j (trimmed j a)| ≤ 3*K*Z*(1/Real.sqrt (2^j)) := by
  rw [val,val,←sub_div,form_outer,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive]
  refine (form_le e (fun i hi => p i (Finset.mem_filter.mp hi).1) h.outer).trans_eq ?_
  ring

theorem Budget.close (h : Budget c w fl j Z) {b : Vec → Vec} {a : Ix → Vec} {E : Finset Vec}
    (e : 0 ≤ ε) (m : Valid E j a)
    (p : ∀ i ∈ boardN j, inside (last j) i → ∀ o, |b (corner j i) o - a i o| ≤ ε) :
    |val c w fl j (trimmed j (b ∘ corner j)) - val c w fl j a| ≤ 3*ε*Z := by
  refine h.diff e ?_
  intro i hi o
  by_cases g : inside (last j) i
  · rw [trimmed,if_pos g]
    exact p i hi g o
  simp only [trimmed,if_neg g,(m i hi).2 g,sub_self,abs_zero]
  exact e

#print axioms Budget.trim
#print axioms Budget.close
end FH.G22
