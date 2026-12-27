/- Split time into equal half-open pieces. The exact convention at an
   event on a splitting plane agrees with both prefix and suffix tests. -/
import FH.J30_Pay
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J31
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

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}


def atTime (E : Patch) (V : Box) (d : ℝ) (n : ℕ) := V.t0+E.t+n*d

lemma cut (E : Patch) (V : Box) (p : 0 ≤ d) (n : ℕ) (e : Ev) :
    (wt E (((n+1:ℕ):ℝ)*d)).move V e =
    (wt E ((n:ℝ)*d)).move V e + (slice E d n).move V e := by
  obtain ⟨t,a⟩ := e
  cases a with
  | pin => simp [Patch.move]
  | move x hor a b a' b' =>
    simp only [wt,slice,Patch.move,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← add_assoc]
    exact J25.split_t (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p])
      (by linarith) _ _

lemma seg_cut (E : Patch) (V : Box) (p : 0 ≤ d) (n : ℕ) (ℓ : List Ev)
    (g : ℝ → Prop) [DecidablePred g] :
    seg (wt E (((n+1:ℕ):ℝ)*d)) V ℓ g =
    seg (wt E ((n:ℝ)*d)) V ℓ g + seg (slice E d n) V ℓ g := by
  induction ℓ with
  | nil => simp [seg]
  | cons e ℓ ih =>
    simp only [seg,List.map_cons,List.sum_cons,cut E V p n] at ih ⊢
    split <;> linarith

lemma when_moved {V : Box} (h : E.move V e ≠ 0) :
    V.t0+E.t ≤ e.1 ∧ e.1 < V.t0+E.t+E.dt := by
  obtain ⟨t,a⟩ := e
  cases a with
  | pin => simp [Patch.move] at h
  | move x hor a b a' b' =>
    cases hor <;> simp only [Patch.move,Bool.false_eq_true,if_false,if_true] at h <;>
      split at h <;> try contradiction
    all_goals rename_i v; exact ⟨v.1,v.2.1⟩

lemma seg_zero (E : Patch) (V : Box) (ℓ : List Ev)
    (g : ℝ → Prop) [DecidablePred g]
    (h : ∀ t, V.t0+E.t ≤ t → t < V.t0+E.t+E.dt → ¬ g t) : seg E V ℓ g = 0 := by
  induction ℓ with
  | nil => simp [seg]
  | cons e ℓ ih =>
    simp only [seg,List.map_cons,List.sum_cons] at ih ⊢
    by_cases u : E.move V e = 0
    · simp [u,ih]
    have m := when_moved u
    rw [if_neg (h _ m.1 m.2),zero_add,ih]

end FH.J31
#print axioms FH.J31.seg_cut
