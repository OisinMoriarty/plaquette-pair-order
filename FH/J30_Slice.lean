/- Equal real-time slices, with the original spatial footprint.
   A slice is long only along its tangential spatial coordinate. -/
import FH.J30_Strip
import FH.J23_Sum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J30
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}


def slice (E : Patch) (w : ℝ) (i : ℕ) := { E with t := E.t + i*w, dt := w }

structure Across (E : Patch) (i₀ : Fin 3) (r : ℝ) : Prop where
  dir : E.dir ≠ 2
  axis : i₀ ≠ E.dir
  sec : i₀ ≠ 2
  len : r/2 ≤ size E i₀ ∧ size E i₀ ≤ 2*r
  dt : E.dt = r

lemma Across.size (z : Across E i₀ r) (w : ℝ) (j : ℕ) :
    J25.size (slice E w j) i₀ = J25.size E i₀ := by
  have a := z.sec
  fin_cases i₀ <;> first | rfl | exact (a rfl).elim

lemma Across.band (z : Across E i₀ r) (p : 0 ≤ d) (q : d ≤ r) (j : ℕ) :
    Band (slice E d j) i₀ d := by
  refine ⟨z.axis,p,?_,?_⟩
  · rw [z.size]
    linarith [z.len.1]
  · intro i x y
    change i ≠ E.dir at x
    have u : i = 2 := by
      have a := z.dir
      have b := z.axis
      have c := z.sec
      omega
    rw [u]
    change d/2 ≤ d ∧ d ≤ 2*d
    constructor <;> linarith

lemma Across.inside (z : Across E i₀ r) (g : In Q k cp o E)
    (p : 0 ≤ d) (h : (n:ℝ)*d = r) (hj : j < n) :
    In Q k cp o (slice E d j) := by
  intro u t ht
  obtain ⟨a,b,c,e,f,v⟩ := g u t ht
  have w : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have l := (mul_le_mul_of_nonneg_right w p).trans_eq h
  rw [z.dt] at v
  refine ⟨a,b,c,e,?_,?_⟩
  · simp only [slice]
    linarith only [f,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) p]
  · simp only [slice]
    linarith only [v,l]

def settled (P : Params) (E : Patch) (i₀ : Fin 3) (η d : ℝ)
    (n : ℕ) (lam : Record) (V : Box) (ℓ : List Ev) :=
  ∑ j ∈ Finset.range n, due P (slice E d j) i₀ η d lam V ℓ

lemma settled_meas (P : Params) (E : Patch) (i₀ : Fin 3) (η d : ℝ)
    (n : ℕ) (lam : Record) (V : Box) :
    Meas (settled P E i₀ η d n lam V) := fun m ev =>
  Finset.measurable_sum _ fun _ _ => due_meas _ _ _ _ _ _ _ m ev

end FH.J30
#print axioms FH.J30.Across.inside
