/-
  Operation B. Explicit division of a cube of n³ cells into the block and
  the one-cell shell. The indices, physical positions and seam times here
  are those of the actual division, with the block at (1,1,1).
-/
import FH.SH_Graph
import FH.SH_ShB
import FH.SH_Leaf
noncomputable section
namespace FH.QG.SH.B
open FH FH.QF FH.KG Finset
variable {n m : ℕ} {Q : Box} {y : Site × ℝ}

abbrev Index (n : ℕ) := Fin (skin n).card
def ix (n : ℕ) (i : Index n) : N3 := ((skin n).equivFin.symm i).val
theorem ix_mem (n : ℕ) (i : Index n) : ix n i ∈ skin n := ((skin n).equivFin.symm i).property
theorem ix_inj (n : ℕ) : Function.Injective (ix n) :=
  fun _ _ h => (skin n).equivFin.symm.injective (Subtype.ext h)
theorem ix_onto {u : N3} (hu : u ∈ skin n) : ∃ i, ix n i = u :=
  ⟨(skin n).equivFin ⟨u, hu⟩, by simp [ix]⟩

def start (n : ℕ) (o : Option (Index n)) : N3 := o.elim (fun _ => 1) (ix n)
def stop (n : ℕ) (o : Option (Index n)) : N3 :=
  o.elim (fun _ => n - 1) (fun i d => ix n i d + 1)

theorem fam (hn : 3 ≤ n) : Fam univ n (start n) (stop n) := by
  constructor
  · intro o _ d
    cases o with
    | none => simp [start, stop]; omega
    | some i => exact ⟨Nat.lt_succ_self _, (mem_skin.1 (ix_mem n i)).1 d⟩
  intro u hu
  have eq : ∀ i, (∀ d, start n (some i) d ≤ u d ∧ u d < stop n (some i) d) ↔ ix n i = u := by
    intro i
    change (∀ d, ix n i d ≤ u d ∧ u d < ix n i d + 1) ↔ _
    exact ⟨fun h => funext fun d => by have := h d; omega, fun h d => by rw [h]; omega⟩
  by_cases hi : u ∈ inner n
  · refine ⟨none, ⟨mem_univ _, mem_inner.1 hi⟩, ?_⟩
    rintro (_|i) ⟨-, h⟩
    · rfl
    · exact False.elim ((mem_sdiff.1 (ix_mem n i)).2 ((eq i).1 h ▸ hi))
  · obtain ⟨i, rfl⟩ := ix_onto (n := n) (u := u) (mem_sdiff.2 ⟨hu, hi⟩)
    refine ⟨some i, ⟨mem_univ _, (eq i).2 rfl⟩, ?_⟩
    rintro (_|j) ⟨-, h⟩
    · exact False.elim (hi (mem_inner.2 h))
    · exact congrArg some (ix_inj n ((eq j).1 h))

/-- The mesh used only for the geometric division. Refinement into
elementary tiles is independent of the proof of the division. -/
def coarse (Q : Box) (n m : ℕ) : Gd where
  M := n
  R := 1
  X := ![fun k => Q.x1 + k * m, fun k => Q.x2 + k * m]
  T := fun k => Q.t0 + k * m
theorem coarse_ok (hn : 0 < n) (hm : 16 ≤ (m : ℝ)) (h1 : Q.L1 = n * m)
    (h2 : Q.L2 = n * m) (ht : Q.len = (n : ℝ) * m) : (coarse Q n m).Ok Q m := by
  refine ⟨hn, Nat.one_pos, hm, fun d => ⟨by linarith, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    fin_cases d <;> simp [coarse, Gd.P] <;> linarith
  all_goals simp [coarse, Gd.N, Box.t1, h1, h2, ht]

/-- A cell whose spatial planes use the same rounding origin as the cut cell. -/
def cell (Q : Box) (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (u : N3) : Box where
  x1 := Q.x1 + u 0 * m
  x2 := Q.x2 + u 1 * m
  L1 := m
  L2 := m
  t0 := Q.t0 + u 2 * m
  len := m
  s := m
  ph := ⟨y.1, false, false, false⟩
  hlen := by exact_mod_cast hm

theorem cell_cube (hm : 0 < m) (u : N3) (h1 : (b₀ : ℤ) ∣ Q.x1 - y.1.1)
    (h2 : (b₀ : ℤ) ∣ Q.x2 - y.1.2) (hd : b₀ ∣ m) : (cell Q m hm y u).IsCube := by
  have hd' : (b₀ : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
  unfold Box.IsCube Box.OnLattice
  simp only [cell]
  exact ⟨⟨by rw [add_sub_right_comm]; exact dvd_add h1 (dvd_mul_of_dvd_right hd' _),
          by rw [add_sub_right_comm]; exact dvd_add h2 (dvd_mul_of_dvd_right hd' _), hd, hd⟩,
    trivial, by rw [sub_self, abs_zero]; positivity, trivial⟩
theorem cell_near {P : Params} {c : DConst} (hp : D1 P c) (hm : 0 < m) (u : N3)
    (h1 : (b₀ : ℤ) ∣ Q.x1 - y.1.1) (h2 : (b₀ : ℤ) ∣ Q.x2 - y.1.2) (hd : b₀ ∣ m) :
    Near c (cell Q m hm y u) :=
  near_cube hp (cell_cube hm u h1 h2 hd) (by show (0 : ℝ) ≤ m; positivity)

def cells (Q : Box) (n m : ℕ) (hm : 0 < m) (y : Site × ℝ) (i : Index n) : Box :=
  cell Q m hm y (ix n i)

theorem cell_eq (Q : Box) (n m : ℕ) (hm : 0 < m) (y : Site × ℝ) (i : Index n) :
    (coarse Q n m).bx ⟨y.1, false, false, false⟩ m (start n (some i)) (stop n (some i)) =
    cells Q n m hm y i := by
  have e1 (x : ℤ) (k : ℕ) : (x + ((k + 1 : ℕ) : ℤ) * m - (x + k * m)).toNat = m := by
    push_cast; ring_nf; simp
  have et (x : ℝ) (k : ℕ) : x + ((k + 1 : ℕ) : ℝ) * m - (x + k * m) = m := by push_cast; ring
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [Gd.bx, coarse, start, stop, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, e1, et, if_pos h, cells, cell]

theorem block_eq (Q : Box) (hm : 0 < m) (hn : 3 ≤ n) (y : Site × ℝ) :
    (coarse Q n m).bx ⟨y.1, false, false, false⟩ m (start n none) (stop n none) =
    blk Q m (n - 2) hm (by omega) y := by
  have e1 (x : ℤ) : (x + ((n - 1 : ℕ) : ℤ) * m - (x + m)).toNat = (n - 2) * m := by
    have h : x + ((n - 1 : ℕ) : ℤ) * m - (x + m) = (((n - 2) * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    rw [h, Int.toNat_natCast]
  have et (x : ℝ) : x + ((n - 1 : ℕ) : ℝ) * m - (x + m) = ((n - 2 : ℕ) : ℝ) * m := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  have h : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) * m := by
    have : 0 < n - 2 := by omega
    positivity
  simp only [Gd.bx, coarse, start, stop, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, Nat.cast_one, one_mul, e1, et, if_pos h, blk, blockBox]

/-- Full geometric part of the kernel gluing, including the missing central block. -/
theorem layout (hn : 3 ≤ n) (hm : 0 < m) (hm' : 16 ≤ (m : ℝ))
    (h1 : Q.L1 = n * m) (h2 : Q.L2 = n * m) (ht : Q.len = (n : ℝ) * m) (y : Site × ℝ) :
    Lay univ (Bo (blk Q m (n - 2) hm (by omega) y) (cells Q n m hm y))
      Q (Sm3 (coarse Q n m)) (fun o => start n o 2) := by
  have h : (fun o => (coarse Q n m).bx ⟨y.1, false, false, false⟩ m (start n o) (stop n o)) =
      Bo (blk Q m (n - 2) hm (by omega) y) (cells Q n m hm y) := by
    funext o
    cases o with
    | none => exact block_eq Q hm hn y
    | some i => exact cell_eq Q n m hm y i
  rw [← h]
  exact lay_of (sd := fun _ => m) (ph := ⟨y.1, false, false, false⟩)
    (coarse_ok (by omega : 0 < n) hm' h1 h2 ht) (fam hn)

#print axioms cell_near
#print axioms layout
end FH.QG.SH.B
