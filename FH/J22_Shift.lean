/- Covariance of the rounded partition including its internal tiling. -/
import FH.J21_Bins
import FH.SH_JTrace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}



def origin (Q : Box) : Box :=
  {Q with x1 := 0, x2 := 0, t0 := 0, ph := ⟨(0,0),false,false,false⟩}

lemma shift (x a b : ℤ) (j i : ℕ) :
    xplane x false (x+a) (x+b) j i = x + xplane 0 false a b j i := by
  induction j generalizing i with
  | zero => simp only [xplane];split <;> rfl
  | succ j ih =>
    simp only [xplane,ih]
    split
    · rfl
    · rw [← J15.rt]
      congr 1
      push_cast
      ring

lemma inner (x : ℤ) (l k i : ℕ) :
    let h := xplane x false x (x+l) k
    let p := xplane 0 false 0 l k
    (h (i+1)-h i).toNat = (p (i+1)-p i).toNat := by simp [J15.xp]

lemma shift_x {u : Draw Q.s k cp} :
    let V := plot Q k cp o u θ
    px (subBox V k i j l) m n =
      V.x1 + px (subBox (origin Q) k i j l) m n := by
  simp only [plot,origin,subBox,px,inner,Int.zero_add]
  rw [J15.xp,add_assoc]
  exact shift _ _ _ _ _

lemma shift_y {u : Draw Q.s k cp} :
    let V := plot Q k cp o u θ
    py (subBox V k i j l) m n =
      V.x2 + py (subBox (origin Q) k i j l) m n := by
  simp only [plot,origin,subBox,py,inner,Int.zero_add]
  rw [J15.xp,add_assoc]
  exact shift _ _ _ _ _

lemma shift_t {u : Draw Q.s k cp} :
    let V := plot Q k cp o u θ
    tplane (subBox V k i j l) m n =
      V.t0 + tplane (subBox (origin Q) k i j l) m n := by
  simp [plot,origin,subBox,tplane,add_assoc]

lemma off_x {u : Draw Q.s k cp} :
    let V := plot Q k cp o u θ
    (subBox V k i j l).x1 = V.x1 + (subBox (origin Q) k i j l).x1 ∧
    (subBox V k i j l).L1 = (subBox (origin Q) k i j l).L1 := by
  simp [plot,origin,subBox,J15.xp]

lemma off_y {u : Draw Q.s k cp} :
    let V := plot Q k cp o u θ
    (subBox V k i j l).x2 = V.x2 + (subBox (origin Q) k i j l).x2 ∧
    (subBox V k i j l).L2 = (subBox (origin Q) k i j l).L2 := by
  simp [plot,origin,subBox,J15.xp]

end FH.J22
#print axioms FH.J22.shift_x
#print axioms FH.J22.shift_y
