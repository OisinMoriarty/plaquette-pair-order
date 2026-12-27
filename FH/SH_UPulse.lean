/-
  A unit ramp approximates either strict or weak time thresholds, including their exact behavior at integer times.
-/
import FH.SH_HConserve
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

def gate (g : Bool) (s t : ℝ) := if g then past s t else if t < s then 1 else 0

def pulse (g : Bool) (s : ℝ) (k : ℤ) (t : ℝ) := gate g s t - ramp ((k:ℝ)-1) t

structure Band (k : ℤ) (κ : ℝ → ℝ) : Prop where
  small : ∀ t, |κ t| ≤ 1
  time : ∀ t, κ t ≠ 0 → (k:ℝ)-1 ≤ t ∧ t < k+2

theorem ramp_bounds (s t : ℝ) : 0 ≤ ramp s t ∧ ramp s t ≤ 1 := by
  rcases le_total t s with h|h
  · simp [ramp_before h]
  rcases le_total (s+1) t with h'|h'
  · simp [ramp_after h']
  rw [ramp_inside h h'];constructor <;> linarith

theorem pulse_band (g : Bool) (hs : (k₀:ℝ) ≤ s) (hu : s < k₀+2) :
    Band k₀ (pulse g s k₀) := by
  constructor
  · intro t
    rw [pulse,gate,past,abs_le]
    have he := ramp_bounds ((k₀:ℝ)-1) t
    split_ifs <;> constructor <;> linarith
  · intro t ht
    constructor
    · by_contra! h
      apply ht
      rw [pulse,gate,past,if_pos (by linarith : t ≤ s),if_pos (by linarith : t < s),
        ramp_before h.le,ite_self,sub_self]
    · by_contra! h
      apply ht
      rw [pulse,gate,past,if_neg (by linarith : ¬t ≤ s),if_neg (by linarith : ¬t < s),
        ramp_after (by linarith),ite_self,sub_self]

theorem Band.inner (h : Band p.2.2 κ) (hi : Interior Q p) : Inner Q (xy p) κ :=
  hi.locality fun t ht => by
    have hu := h.time t ht
    exact ⟨by linarith,hu.2.le⟩

theorem Band.cell (h : Band k₀ κ) (ht : κ t ≠ 0) :
    ⌊t⌋ = k₀-1 ∨ ⌊t⌋ = k₀ ∨ ⌊t⌋ = k₀+1 := by
  have hu := h.time t ht
  have hl : k₀-1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast;linarith)
  have hh : ⌊t⌋ < k₀+2 := Int.floor_lt.mpr (by push_cast;linarith)
  omega

#print axioms pulse_band
#print axioms Band.cell
end FH.QG.SH.MF.Tr
