import FH.G22_Eval
import FH.V16_All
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

def zone : Set Vec := Set.Icc 0 1

theorem zone_compact : IsCompact zone := isCompact_Icc

theorem Q_in : FHE.Q ⊆ zone := fun _ h =>
  ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩

theorem corner_mem (h : i ∈ boardN j) : corner j i ∈ zone := by
  constructor
  · intro o
    change 0 ≤ (index i o:ℝ) / 2^j
    positivity
  · intro o
    change (index i o:ℝ) / 2^j ≤ 1
    rw [div_le_one (by positivity)]
    have b := idx h o
    exact_mod_cast (show index i o ≤ 2^j by rw [←V22.count];omega)

theorem bound {p : Vec → Vec} (h : Continuous p) :
    ∃ C > 0, ∀ x ∈ zone, ∀ o, |p x o| ≤ C := by
  obtain ⟨C,d⟩ := zone_compact.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max C 1,lt_max_of_lt_right one_pos,fun x hx o => by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((d x hx).trans (le_max_left _ _))⟩

theorem bounded_test {p : Vec → Vec} (h : Continuous p) (Z : ℝ) :
    ∃ L, ∀ {c w fl j}, Budget c w fl j Z → |test c w fl j p| ≤ L := by
  obtain ⟨K,d,e⟩ := bound h
  exact ⟨3*K*Z,fun h => h.bound d.le (fun i hi => e _ (corner_mem hi))⟩

#print axioms bounded_test
end FH.G22
