/-
FH.Ts17_Segment. Split a signed segment, honoring the strict prefix and weak suffix conventions also at ties.
-/
import FH.Ts17_Split
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}

def check (b : Bool) (θ : ℝ) (a : Action) : Prop := if b then a.t < θ else θ ≤ a.t

def seg (R : Box) (lam : Record) (T : Tile) (b : Bool) (θ : ℝ) : ℝ :=
  sumDn ((onTile R lam T).filter fun a => decide (check b θ a))

theorem separate (hl : R.OnLattice) (lam : Record) (T : Tile) (b : Bool) (θ : ℝ) :
    seg R lam T b θ = ∑ i, seg R lam (subT T i) b θ := by
  have e (S : Tile) : seg R lam S b θ =
      (FH.Fin.onSum R lam (fun a => if check b θ a then a.u.dn else 0) S : ℤ) := by
    unfold seg sumDn FH.Fin.onSum
    rw [FH.Fin.sum_filter_list]
  simp only [e]
  rw [← Int.cast_sum]
  exact congrArg (Int.cast (R:=ℝ)) (FH.Fin.onSum_kids hl lam
    (fun a => if check b θ a then a.u.dn else 0) T.f T.j (T.k1,T.k2))

theorem increment (u : Unit1) : |(u.dn:ℝ)| ≤ 2 := by
  obtain ⟨x,a,b⟩ := u
  cases a <;> cases b <;> norm_num [Unit1.dn,Letter.n]

theorem length_dn (l : List Action) : |(sumDn l:ℝ)| ≤ 2 * l.length := by
  induction l with
  | nil => simp [sumDn]
  | cons a l ih =>
    rw [show sumDn (a::l) = a.u.dn + sumDn l from rfl,Int.cast_add,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    exact (abs_add_le ..).trans (by linarith only [increment a.u,ih])

theorem crude (R : Box) (lam : Record) (T : Tile) (b : Bool) (θ : ℝ) :
    |seg R lam T b θ| ≤ 2 * KP R lam T := by
  apply (length_dn _).trans
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (List.length_filter_le ..)) (by norm_num)

theorem on_side (wf : WellFormed R lam) (no : lam.added = [])
    (ht : T.f.temporal = false) (ha : a ∈ onTile R lam T) :
    a.t ∈ ivlt R T.j T.k2 := by
  obtain ⟨m,g⟩ := List.mem_filter.mp ha
  have n : a.kind ≠ .added := by
    intro p
    have e : a ∈ lam.added := List.mem_filter.mpr ⟨m,decide_eq_true p⟩
    simp [no] at e
  have r := (wf a m).2.2.2.2 n
  obtain ⟨f,h⟩ := of_decide_eq_true g
  rw [f] at r
  cases e : T.f <;> simp only [e,Face.temporal,Tile.region] at ht r h <;>
    first | contradiction | (rw [r.1] at h;exact h.2)

theorem lateral (P : Params) (R : Box) (lam : Record) (T : Tile)
    (ht : T.f.temporal = false) :
    flux P R lam T = -(sumDn (onTile R lam T):ℝ) := by
  unfold flux
  cases e : T.f <;> simp [e,Face.temporal] at ht ⊢

#print axioms separate
#print axioms crude
#print axioms on_side
end FH.Ts17
