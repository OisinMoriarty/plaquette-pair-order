/- An unresolved partial slice only sees actual crossings of the
   original tile. Count the signed contribution in absolute value. -/
import FH.J32_Window
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J32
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

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)


lemma within (h : (n:ℝ)*d = E.dt) (p : 0 ≤ d) (j₁ : j < n) (e : Ev) (V : Box) :
    (slice E d j).move V e =
      if V.t0+(slice E d j).t ≤ e.1 ∧ e.1 < V.t0+(slice E d j).t+d then
        E.move V e else 0 := by
  have v : V.t0+E.t ≤ V.t0+(slice E d j).t := by
    simp only [slice]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) p]
  have w : V.t0+(slice E d j).t+d ≤ V.t0+E.t+E.dt := by
    have j₀ : (j:ℝ)+1 ≤ n := by exact_mod_cast j₁
    simp only [slice]
    linarith [mul_le_mul_of_nonneg_right j₀ p]
  rcases e with ⟨s,a⟩
  cases a with
  | pin => simp [Patch.move]
  | move x hor a b a' b' =>
    by_cases u : V.t0+(slice E d j).t ≤ s ∧ s < V.t0+(slice E d j).t+d
    · simp only [Patch.move,show (slice E d j).dt = d from rfl,u.1,u.2,v.trans u.1,u.2.trans_le w,true_and,if_true,and_self]
      rfl
    · have f : (slice E d j).move V (s,.move x hor a b a' b') = 0 :=
        Classical.byContradiction fun g => u (J31.when_moved g)
      exact f.trans (if_neg u).symm

lemma per_move (h : J22.Contact W B T) (u : T.f.temporal = false)
    (nt : e.1 ≠ W.t0) (V : Box) :
    |((J22.rect B T).rel V).move V e| ≤ 2*tick (hit W (B,T) e) := by
  rcases e with ⟨s,p⟩
  cases p with
  | pin =>
    simp only [Patch.move,abs_zero]
    exact mul_nonneg (by norm_num) (tick_nn _)
  | move x hor a b a' b' =>
    rw [J22.transfer h u nt,tick]
    split
    · cases a <;> cases a' <;> norm_num [Letter.n]
    · simp

end FH.J32
#print axioms FH.J32.per_move
