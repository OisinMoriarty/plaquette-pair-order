import FH.G22_Zone
import FH.G22_Lim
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

def evalAt (cs : ℕ → Case) (ws : ℕ → Wit) (p : Vec → Vec) (j : ℕ) (v : Trial) :=
  test (cs v.1) (ws v.1) v.2 j p

def along (cs : ℕ → Case) (ws : ℕ → Wit) (U : Ultrafilter Trial) (p : Vec → Vec) (j : ℕ) :=
  uv U (evalAt cs ws p j)

def limit (cs : ℕ → Case) (ws : ℕ → Wit) (U : Ultrafilter Trial) (p : Vec → Vec) :=
  uv scales (along cs ws U p)

namespace Series
variable (h : Series rk cs ws es n U Z)
include h

theorem tend {p : Vec → Vec} (a : Continuous p) (j : ℕ) :
    Tendsto (evalAt cs ws p j) (U : Filter Trial) (𝓝 (along cs ws U p j)) := by
  obtain ⟨_,b⟩ := bounded_test a Z
  exact uv_t ((h.budget j).mono (fun v c => b c))

theorem approach {p : Vec → Vec} (a : Continuous p) :
    Tendsto (along cs ws U p) (scales : Filter ℕ) (𝓝 (limit cs ws U p)) := by
  obtain ⟨L,b⟩ := bounded_test a Z
  exact uv_t (Eventually.of_forall fun j =>
    uv_le ((h.budget j).mono (fun v c => b c)))

theorem linear (p : Vec → Vec) (a : Continuous p) (q : Vec → Vec) (b : Continuous q) (t : ℝ) :
    limit cs ws U (fun x => t • p x + q x) =
      t*limit cs ws U p + limit cs ws U q := by
  have g (j : ℕ) : along cs ws U (fun x => t • p x + q x) j =
        t*along cs ws U p j + along cs ws U q j := by
    have g : evalAt cs ws (fun x => t • p x + q x) j =
        fun v => t*evalAt cs ws p j v + evalAt cs ws q j v := by
      funext v
      unfold evalAt
      exact test_linear .. 
    unfold along uv
    rw [g]
    exact (((h.tend a j).const_mul t).add (h.tend b j)).limUnder_eq
  unfold limit uv
  rw [show along cs ws U (fun x => t • p x + q x) =
        fun j => t*along cs ws U p j + along cs ws U q j from funext g]
  exact (((h.approach a).const_mul t).add (h.approach b)).limUnder_eq

end Series
#print axioms Series.linear
end FH.G22
