/- A chronological prefix has at most one unresolved strip.
   This is a pointwise estimate for every real cut, including ties. -/
import FH.J31_Cut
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


def row (E : Patch) (V : Box) (ℓ : List Ev) := seg E V ℓ (fun _ => True)

def rows (E : Patch) (V : Box) (ℓ : List Ev) (d : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, |row (slice E d i) V ℓ|

lemma row_zero (E : Patch) (V : Box) (ℓ : List Ev) :
    row (wt E 0) V ℓ = 0 :=
  seg_zero _ _ _ _ (by intro t a b; simp only [wt] at a b; linarith)

lemma row_sum (E : Patch) (V : Box) (ℓ : List Ev) (p : 0 ≤ d) (n : ℕ) :
    |row (wt E ((n:ℝ)*d)) V ℓ| ≤ rows E V ℓ d n := by
  induction n with
  | zero => simp [row_zero,rows]
  | succ n ih =>
    unfold row
    rw [seg_cut E V p n,rows,Finset.sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih le_rfl)

def pre (E : Patch) (V : Box) (ℓ : List Ev) (t : ℝ) :=
  seg E V ℓ (fun x => x < t)
def post (E : Patch) (V : Box) (ℓ : List Ev) (t : ℝ) :=
  seg E V ℓ (fun x => t ≤ x)

lemma complete (E : Patch) (V : Box) (ℓ : List Ev) (t : ℝ) :
    pre E V ℓ t + post E V ℓ t = row E V ℓ := by
  induction ℓ with
  | nil => simp [pre,post,row,seg]
  | cons e ℓ ih =>
    simp only [pre,post,row,seg,List.map_cons,List.sum_cons,if_true] at ih ⊢
    rcases lt_or_ge e.1 t with h|h
    · rw [if_pos h,if_neg (not_le.mpr h)]
      linarith
    · rw [if_neg (not_lt.mpr h),if_pos h]
      linarith

lemma initial (E : Patch) (V : Box) (ℓ : List Ev) (t : ℝ) (p : 0 ≤ d)
    (b : 0 ≤ X) (h : ∀ i < n, |pre (slice E d i) V ℓ t| ≤ X) :
    |pre (wt E ((n:ℝ)*d)) V ℓ t| ≤ rows E V ℓ d n + X := by
  induction n with
  | zero =>
    have f : pre (wt E 0) V ℓ t = 0 :=
      seg_zero _ _ _ _ (by intro s a b; simp only [wt] at a b; linarith)
    simp [f,rows,b]
  | succ n ih =>
    unfold pre
    rw [seg_cut E V p n]
    change |pre (wt E ((n:ℝ)*d)) V ℓ t + pre (slice E d n) V ℓ t| ≤ _
    have u : rows E V ℓ d (n+1) = rows E V ℓ d n + |row (slice E d n) V ℓ| :=
      Finset.sum_range_succ _ n
    rw [u]
    rcases le_total t (V.t0+E.t+(n:ℝ)*d) with ht|ht
    · have f : pre (slice E d n) V ℓ t = 0 :=
        seg_zero _ _ _ _ (by
          intro y a _; simp only [slice,← add_assoc] at a; exact not_lt.mpr (ht.trans a))
      rw [f,add_zero]
      exact (ih fun i hi => h i (by omega)).trans
        (add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl)
    · have f : post (wt E ((n:ℝ)*d)) V ℓ t = 0 :=
        seg_zero _ _ _ _ (by
          intro y _ u; simp only [wt] at u; exact not_le.mpr (u.trans_le ht))
      have l := complete (wt E ((n:ℝ)*d)) V ℓ t
      rw [f,add_zero] at l
      rw [l]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h n (by omega)))
      exact (row_sum E V ℓ p n).trans (le_add_of_nonneg_right (abs_nonneg _))

end FH.J31
#print axioms FH.J31.initial
