/- Finite representatives of all tests with a given alphabet. -/
import FH.V22_Expected
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

open FH.QG.SH.MF.Tr
variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}

def Answers (Y : Fixd) (c : Case) (w : Wit) (q : Vec → ℝ) (Z : Finset Vec)
    (j : ℕ) (B : ℝ) (fl : FreeList) : Prop :=
  ∀ a, Valid Z j a → score Y c w j a fl ≤ c.T*(qAvg q j a + B)

theorem same_probe {a' : Ix → Vec} (h : ∀ i ∈ cells (last j), a i = a' i) :
    probe Y c w q j a B fl = probe Y c w q j a' B fl := by
  have eq : qSum q j a = qSum q j a' := Finset.sum_congr rfl fun i hi => by rw [h i hi]
  have eo : readout c j a w.b (w.h fl) = readout c j a' w.b (w.h fl) :=
    Finset.sum_congr rfl fun i hi => by rw [h i hi]
  simp only [probe,score,incrementRead,qAvg,eq,eo]

theorem roster (Z : Finset Vec) (j : ℕ) :
    ∃ I : Finset (Ix → Vec), (∀ a ∈ I, Valid Z j a) ∧
      ∀ a, Valid Z j a → ∃ a' ∈ I, ∀ i ∈ cells (last j), a i = a' i := by
  let E := cells (last j)
  let U := insert (0 : Vec) Z
  let val (b : ↑E → ↑U) (i : Ix) : Vec := if hi : i ∈ E then b ⟨i,hi⟩ else 0
  refine ⟨(Finset.univ.image val).filter (Valid Z j),fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro a hv
  have hu (i : ↑E) : a i ∈ U := by
    rcases hv i i.2 with ⟨p,r⟩
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h => p (by by_contra t;exact h (r t)))
  let b (i : ↑E) : ↑U := ⟨a i,hu i⟩
  have he (i : Ix) (hi : i ∈ E) : a i = val b i := by simp only [val,dif_pos hi,b]
  refine ⟨val b,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,?_⟩,he⟩
  intro i hi;rw [← he i hi];exact hv i hi

#print axioms roster
#print axioms same_probe
end FH.V22
