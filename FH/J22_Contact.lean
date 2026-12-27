/- A contact cube lies in the core and has one of its sides in the
   corresponding boundary plane, including on a rounded grid. -/
import FH.J22_Axis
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



structure Contains (W B : Box) : Prop where
  x : W.x1 ≤ B.x1
  y : W.x2 ≤ B.x2
  t : W.t0 ≤ B.t0
  X : B.x1 + B.L1 ≤ W.x1 + W.L1
  Y : B.x2 + B.L2 ≤ W.x2 + W.L2
  top : B.t1 ≤ W.t1

def On (W B : Box) : Face → Prop
 | .x1lo => B.x1 = W.x1
 | .x1hi => B.x1+B.L1 = W.x1+W.L1
 | .x2lo => B.x2 = W.x2
 | .x2hi => B.x2+B.L2 = W.x2+W.L2
 | .tlo => B.t0 = W.t0
 | .thi => B.t1 = W.t1

structure Contact (W B : Box) (T : Tile) : Prop extends Contains W B where
  panel : Panel B T
  edge : On W B T.f

lemma step {x : ℕ → ℤ} (h : Monotone x) {a b : ℕ} (p : a ≤ b) :
    x a + (x b - x a).toNat = x b := by
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h p))];ring

lemma last_core (hk : 5 ≤ k) (V : Box) :
    (coreBox V k hk).t1 = tplane V k (2^k-2) := by
  have s := J8.level hk
  simp only [coreBox,Box.t1,tplane,Nat.cast_sub (show 2 ≤ 2^k by omega)]
  push_cast
  field_simp
  ring

lemma last_sub (V : Box) (k i j l : ℕ) :
    (subBox V k i j l).t1 = tplane V k (l+1) := by
  simp only [subBox,Box.t1,tplane];push_cast;ring

lemma contact (v : Grid P V k) (hk : 5 ≤ k)
    (p : (i,j,l,T.f) ∈ corePatch k) (a : T ∈ allTiles P.B (subBox V k i j l)) :
    Contact (coreBox V k hk) (subBox V k i j l) T := by
  have I : 2 ≤ i ∧ i < 2^k-2 := p.1 i (by simp)
  have J : 2 ≤ j ∧ j < 2^k-2 := p.1 j (by simp)
  have L : 2 ≤ l ∧ l < 2^k-2 := p.1 l (by simp)
  have H := J8.level hk
  have x := px_m v.lat k
  have y := py_m v.lat k
  have t := (FH.Fin.halving_t V).monotone k
  let W := coreBox V k hk
  let B := subBox V k i j l
  have sx : B.x1 + B.L1 = px V k (i+1) := step x (Nat.le_succ i)
  have sy : B.x2 + B.L2 = py V k (j+1) := step y (Nat.le_succ j)
  have cx : W.x1 + W.L1 = px V k (2^k-2) := step x (by omega)
  have cy : W.x2 + W.L2 = py V k (2^k-2) := step y (by omega)
  have st : B.t1 = tplane V k (l+1) := last_sub ..
  have ct : W.t1 = tplane V k (2^k-2) := last_core hk _
  refine ⟨⟨x I.1,y J.1,t L.1,sx.le.trans ((x I.2).trans_eq cx.symm),
    sy.le.trans ((y J.2).trans_eq cy.symm),st.le.trans ((t L.2).trans_eq ct.symm)⟩,
    J21.piece v (by omega) (by omega) a,?_⟩
  change On W B T.f
  have z := p.2
  dsimp only at z
  cases hf : T.f <;> rw [hf] at z <;> simp only [On] at *
  case x1lo => exact congrArg (px V k) z
  case x2lo => exact congrArg (py V k) z
  case tlo => exact congrArg (tplane V k) z
  case x1hi =>
    rw [sx,cx]
    exact congrArg (px V k) (by omega)
  case x2hi =>
    rw [sy,cy]
    exact congrArg (py V k) (by omega)
  case thi =>
    rw [st,ct]
    exact congrArg (tplane V k) (by omega)

end FH.J22
#print axioms FH.J22.contact
