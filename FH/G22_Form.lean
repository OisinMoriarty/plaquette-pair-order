import FH.G22_Cascade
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

def form (H : Observer) (fl : FreeList) (I : Finset ι) (f : ι → Box)
    (a : ι → Vec) : ℝ :=
  ∑ o, ∑ i ∈ I, a i o * H.J o (f i) fl

theorem form_linear (H : Observer) (fl : FreeList) (I : Finset ι) (f : ι → Box)
    (a b : ι → Vec) (t : ℝ) :
    form H fl I f (fun i => t • a i + b i) = t*form H fl I f a + form H fl I f b := by
  simp only [form,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem form_sub (H : Observer) (fl : FreeList) (I : Finset ι) (f : ι → Box)
    (a b : ι → Vec) :
    form H fl I f (fun i => a i - b i) = form H fl I f a - form H fl I f b := by
  simp only [form,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem form_le {a : ι → Vec} (e : 0 ≤ t)
    (p : ∀ i ∈ I, ∀ o, |a i o| ≤ t)
    (h : ∀ o, amount H o I f fl ≤ K) :
    |form H fl I f a| ≤ 3*t*K := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have r (o) : |∑ i ∈ I, a i o * H.J o (f i) fl| ≤ t*K := by
    refine (Finset.abs_sum_le_sum_abs ..).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h o) e))
    rw [amount,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right (p i hi o) (abs_nonneg _)
  rw [Fin.sum_univ_three]
  linarith only [r 0,r 1,r 2]

theorem form_finer {p : τ → ι} (h : Cut I f Q) (u : Cut J g Q)
    (a : ∀ j ∈ J, p j ∈ I) (b : ∀ j ∈ J, region (g j) ⊆ region (f (p j)))
    (H : Observer) (fl : FreeList) (v : ι → Vec) :
    form H fl I f v = form H fl J g (v ∘ p) :=
  Finset.sum_congr rfl fun o _ => refineSum h u a b H o fl (fun i => v i o)

#print axioms form_le
#print axioms form_finer
end FH.G22
