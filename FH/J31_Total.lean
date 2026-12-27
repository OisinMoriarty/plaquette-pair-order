/- The entire prefix/suffix family can be discarded on the same
   exceptional event. A deterministic allowance pays for the bounded
   part of each strip flux. -/
import FH.J31_Prefix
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


def loss (E : Patch) (i₀ : Fin 3) (V : Box) (ℓ : List Ev) (η d : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, debt η (size E i₀) d (row (slice E d j) V ℓ)

lemma loss_nn : 0 ≤ loss E i₀ V ℓ η d n := Finset.sum_nonneg (fun _ _ => debt_nn ..)

lemma settled_eq (z : Across E i₀ r) (P : Params)
    (η d : ℝ) (n : ℕ) (lam : Record) (V : Box) (ℓ : List Ev) :
    settled P E i₀ η d n lam V ℓ = er (loss E i₀ V ℓ η d n) := by
  unfold settled loss
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => debt_nn ..)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a : (slice E d j).dir ≠ 2 := z.dir
  simp only [due,z.size,face,Patch.flux,if_neg a,row,seg,if_true]

lemma rows_le (z : Across E i₀ r) (hd : (n:ℝ)*d = r)
    (p : 0 ≤ η) (pr : 0 ≤ r) :
    rows E V ℓ d n ≤ loss E i₀ V ℓ η d n + 4 * η * r^2 := by
  have one (j : ℕ) :
      |row (slice E d j) V ℓ| ≤ debt η (size E i₀) d (row (slice E d j) V ℓ)
        + 2*η*size E i₀*d := sub_le_iff_le_add.mp (le_max_right _ _)
  refine (Finset.sum_le_sum (s:=Finset.range n) (fun j _ => one j)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  calc
    _ = 2*η*r*size E i₀ := by rw [← hd]; ring
    _ ≤ 2*η*r*(2*r) := mul_le_mul_of_nonneg_left z.len.2 (by positivity)
    _ = 4*η*r^2 := by ring

lemma segments (E : Patch) (V : Box) (ℓ : List Ev) (t : ℝ) (p : 0 ≤ d)
    (hd : (n:ℝ)*d = E.dt)
    (b : 0 ≤ X) (h : ∀ i < n, |pre (slice E d i) V ℓ t| ≤ X) :
    |pre E V ℓ t| ≤ 2 * rows E V ℓ d n + X ∧
    |post E V ℓ t| ≤ 2 * rows E V ℓ d n + X := by
  have a := initial E V ℓ t p b h
  have u := row_sum E V ℓ p n
  have e : wt E ((n:ℝ)*d) = E := by rw [hd];rfl
  rw [e] at a u
  refine ⟨by linarith [abs_nonneg (row E V ℓ)],?_⟩
  have l := abs_sub (row E V ℓ) (pre E V ℓ t)
  rw [← complete E V ℓ t,add_sub_cancel_left] at l
  linarith [show |pre E V ℓ t + post E V ℓ t| ≤ rows E V ℓ d n by rw [complete];exact u]

end FH.J31
#print axioms FH.J31.segments
