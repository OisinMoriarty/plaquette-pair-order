/- Additivity of the positive oriented bond count at a tangential cut. -/
import FH.J25_Pieces
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J25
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



lemma split_i {α : Type} [LinearOrder α] {l m r x : α} (lm : l ≤ m) (mr : m ≤ r)
    (p : Prop) [Decidable p] (z : ℝ) :
    (if p ∧ l ≤ x ∧ x < r then z else 0) =
      (if p ∧ l ≤ x ∧ x < m then z else 0) + (if p ∧ m ≤ x ∧ x < r then z else 0) := by
  rcases lt_or_ge x m with h|h
  · simp [h,h.trans_le mr,not_le.mpr h]
  · simp [h,lm.trans h,not_lt.mpr h]

lemma split_t {l m r x : ℝ} (lm : l ≤ m) (mr : m ≤ r)
    (p : Prop) [Decidable p] (z : ℝ) :
    (if l ≤ x ∧ x < r ∧ p then z else 0) =
      (if l ≤ x ∧ x < m ∧ p then z else 0) + (if m ≤ x ∧ x < r ∧ p then z else 0) := by
  simpa only [and_assoc,and_left_comm,and_comm] using split_i (x:=x) lm mr p z

lemma move_add (h : (m:ℝ) ≤ size E i₀) (v : i₀ ≠ E.dir)
    (V : Box) (e : Ev) :
    E.move V e = (left E i₀ m).move V e + (right E i₀ m).move V e := by
  rcases e with ⟨t,p⟩
  cases p with
  | pin => simp [Patch.move]
  | move x hor a b a' b' =>
    fin_cases i₀
    · change (m:ℝ) ≤ E.w at h
      have u : m ≤ E.w := by exact_mod_cast h
      have d : E.dir ≠ 0 := Ne.symm v
      cases hor <;> simp [Patch.move,left,right,wx,d,Int.natCast_sub u,← add_assoc]
      have h1 : V.x1 + E.x ≤ V.x1 + E.x + (m:ℤ) := by omega
      have h2 : V.x1 + E.x + (m:ℤ) ≤ V.x1 + E.x + E.w := by omega
      simpa only [and_assoc] using split_i (x:=x.1) h1 h2
        (V.t0 + E.t ≤ t ∧ t < V.t0 + E.t + E.dt ∧ E.dir = 1 ∧ x.2+1 = V.x2 + E.y)
        ((a.n:ℝ) - a'.n)
    · change (m:ℝ) ≤ E.h at h
      have u : m ≤ E.h := by exact_mod_cast h
      have d : E.dir ≠ 1 := Ne.symm v
      cases hor <;> simp [Patch.move,left,right,wy,d,Int.natCast_sub u,← add_assoc]
      have h1 : V.x2 + E.y ≤ V.x2 + E.y + (m:ℤ) := by omega
      have h2 : V.x2 + E.y + (m:ℤ) ≤ V.x2 + E.y + E.h := by omega
      simpa only [and_assoc] using split_i (x:=x.2) h1 h2
        (V.t0 + E.t ≤ t ∧ t < V.t0 + E.t + E.dt ∧ E.dir = 0 ∧ x.1+1 = V.x1 + E.x)
        ((a.n:ℝ) - a'.n)
    · change (m:ℝ) ≤ E.dt at h
      have a : (0:ℝ) ≤ m := Nat.cast_nonneg _
      cases hor <;> simp [Patch.move,left,right,wt,← add_assoc] <;>
        apply split_t <;> linarith

end FH.J25
#print axioms FH.J25.move_add
