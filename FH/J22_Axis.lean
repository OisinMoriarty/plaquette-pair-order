/- Basic half-open spatial intervals. -/
import FH.J21_Panel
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



def xp (x : ℤ) (l : ℕ) (u : ℤ) (f : Bool) := xplane u f x (x+l)

lemma mono {x u : ℤ} {f : Bool}
    (h : (b₀:ℤ) ∣ x-u) (p : b₀ ∣ l) (k : ℕ) :
    Monotone (xp x l u f k) := by
  intro i j w
  exact_mod_cast (FH.Fin.halving_x u f x l h p).monotone k w

lemma band {x u : ℤ} {f : Bool}
    (h : (b₀:ℤ) ∣ x-u) (p : b₀ ∣ l) (v : i < 2^k) :
    x ≤ xp x l u f k i ∧ xp x l u f k i ≤ xp x l u f k (i+1) ∧
      xp x l u f k (i+1) ≤ x+l := by
  have b := FH.Fin.halving_x u f x l h p
  have z : xp x l u f k 0 = x := by exact_mod_cast b.zero k
  have e : xp x l u f k (2^k) = x+l := by exact_mod_cast b.last k
  have m := mono (f := f) h p k
  exact ⟨z.symm.le.trans (m (Nat.zero_le i)),m (Nat.le_succ _),(m v).trans_eq e⟩

lemma px_m (h : Q.OnLattice) (k : ℕ) : Monotone (px Q k) :=
  mono h.1 h.2.2.1 k

lemma py_m (h : Q.OnLattice) (k : ℕ) : Monotone (py Q k) :=
  mono h.2.1 h.2.2.2 k


structure Rail (l u x y : ℤ) (r : ℝ) : Prop where
  lo : l ≤ x
  hi : y ≤ u
  lt : x < y
  low : r/2 ≤ (y-x).toNat
  top : ((y-x).toNat:ℝ) ≤ 2*r

lemma rail {l u x y : ℤ}
    (p : l ≤ x ∧ x ≤ y ∧ y ≤ u) (w : 8192 ≤ r)
    (h : r*7/8 ≤ ((Finset.Ico x y).card:ℝ) ∧ ((Finset.Ico x y).card:ℝ) ≤ 5/4*r) :
    Rail l u x y r := by
  rw [Int.card_Ico] at h
  have t : 0 < (y-x).toNat := by exact_mod_cast (show 0 < ((y-x).toNat:ℝ) by linarith)
  exact ⟨p.1,p.2.2,by omega,by linarith,by linarith⟩

lemma axis_x (h : Panel B T) (p : i < 2^T.j) :
    Rail B.x1 (B.x1 + B.L1) (px B T.j i) (px B T.j (i+1)) (T.width B) :=
  rail (band (f:=B.ph.up1) h.lat.1 h.lat.2.2.1 p) h.width (h.x_card p)

lemma axis_y (h : Panel B T) (p : i < 2^T.j) :
    Rail B.x2 (B.x2 + B.L2) (py B T.j i) (py B T.j (i+1)) (T.width B) :=
  rail (band (f:=B.ph.up2) h.lat.2.1 h.lat.2.2.2 p) h.width (h.y_card p)

end FH.J22
#print axioms FH.J22.axis_x
