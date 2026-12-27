/- Rigid translations of spatial dyadic planes and core sides. -/
import FH.J12_Density
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J15
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f)
variable {L : ℕ} {x : ℤ} {e : FreeEvent}


lemma rt (x : ℤ) (m : ℚ) :
    roundTo x false (x+m) = x + roundTo 0 false m := by
  simp [roundTo]

lemma xp (x : ℤ) (L j i : ℕ) :
    xplane x false x (x+L) j i = x + xplane 0 false 0 L j i := by
  induction j generalizing i with
  | zero => simp only [xplane];split <;> simp
  | succ j ih =>
    simp only [xplane,ih]
    split
    · rfl
    · rw [← rt]
      congr 1
      push_cast
      ring

def off (L k : ℕ) : ℤ := xplane 0 false 0 L k 2

def width (L k : ℕ) :=
  (xplane 0 false 0 L k (2^k-2) - off L k).toNat

def wall (L k cp : ℕ) (o : ℤ) (i : ℕ) : ℤ := base cp o i + off L k

lemma core_shift (Q : Box) (hk : 5 ≤ k) (cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ) :
    let B := coreBox (plot Q k cp o i t) k hk
    B.x1 = wall Q.L1 k cp o.1 i.1 ∧ B.x2 = wall Q.L2 k cp o.2 i.2.1 ∧
    B.L1 = width Q.L1 k ∧ B.L2 = width Q.L2 k := by
  simp [coreBox,plot,wall,xp,width,off]

lemma inj {p : ℕ} {i j : Fin p} (h : 1 ≤ cp)
    (e : wall L k cp x i = wall L k cp x j) : i = j := by
  simp only [wall,base,add_left_inj,add_right_inj] at e
  have hp : (cp:ℤ) ≠ 0 := by omega
  exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hp e)

end FH.J15
#print axioms FH.J15.core_shift
