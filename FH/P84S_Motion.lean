/-
Affine involutions for the interior chart. Coordinates are indexed by
twice the offset of their centre from their stored integer. Hence 0/1
in space and 1/2 in time for ordinary/midpoint coordinates.
-/
import FH.P84S_Outer
open FH.PA
noncomputable section
namespace FH.P84S

inductive Sign where
  | keep
  | turn (c : ℤ)
  deriving DecidableEq

namespace Sign

def idx : Sign → ℤ → ℤ → ℤ
  | .keep, _, z => z
  | .turn c, k, z => c - z - k
def real : Sign → ℝ → ℝ
  | .keep, t => t
  | .turn c, t => c - t
def rev : Sign → Bool
  | .keep => false
  | .turn _ => true

variable (a : Sign) {n : ℕ} [NeZero n]

def slot (k : ℤ) (i : Fin n) := tj n (a.idx k (i : ℕ))

@[simp] theorem idx_idx (k i : ℤ) : a.idx k (a.idx k i) = i := by
  cases a <;> simp only [idx] ; omega
@[simp] theorem real_real (t : ℝ) : a.real (a.real t) = t := by
  cases a <;> simp [real]
@[simp] theorem slot_turn (k i : ℤ) :
    a.slot k (tj n i) = tj n (a.idx k i) := by
  apply Fin.ext
  have hz := Int.emod_nonneg i (b := (n:ℤ)) (by have := NeZero.pos n; omega)
  simp only [slot, tj, Int.toNat_of_nonneg hz]
  cases a with
  | keep => simp [idx]
  | turn c =>
    simp only [idx]
    rw [show c - i % n - k = c - k - i % n by ring,
      show c - i - k = c - k - i by ring, Int.sub_emod, Int.emod_emod]
    rw [← Int.sub_emod]

@[simp] theorem tj_self (i : Fin n) : tj n (i : ℕ) = i := by
  apply Fin.ext
  change (((i:ℕ):ℤ) % n).toNat = _
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)]
  simp

@[simp] theorem slot_slot (k : ℤ) (i : Fin n) :
    a.slot k (a.slot k i) = i := by
  change a.slot k (tj n _) = _
  rw [slot_turn, idx_idx, tj_self]

@[simp] theorem keep_slot (k : ℤ) (i : Fin n) : Sign.keep.slot k i = i :=
  tj_self _

theorem int_iff (t : ℝ) : Int.fract (a.real t) = 0 ↔ Int.fract t = 0 := by
  have help (a : Sign) (t : ℝ) (h : Int.fract t = 0) : Int.fract (a.real t) = 0 := by
    have ht := sub_eq_zero.mp (show t - (⌊t⌋ : ℝ) = 0 from h)
    cases a with
    | keep => exact h
    | turn c =>
      rw [real, ht, ← Int.cast_sub, Int.fract_intCast]
  exact ⟨fun h => by simpa only [real_real] using help a (a.real t) h, help a t⟩

theorem open_floor {t : ℝ} (h : Int.fract t ≠ 0) :
    ⌊a.real t⌋ = a.idx 1 ⌊t⌋ := by
  have hn : ∀ m : ℤ, t ≠ m := fun m e => h (by rw [e, Int.fract_intCast])
  cases a with
  | keep => rfl
  | turn c =>
    rw [real, idx, sub_eq_add_neg, add_comm, Int.floor_add_intCast,
      floor_neg_nonint hn]
    omega

theorem station_floor {t : ℝ} (h : Int.fract t = 0) :
    ⌊a.real t⌋ - 1 = a.idx 2 (⌊t⌋ - 1) := by
  have ht := sub_eq_zero.mp (show t - (⌊t⌋ : ℝ) = 0 from h)
  cases a with
  | keep => rfl
  | turn c =>
    rw [real, idx, ht, ← Int.cast_sub, Int.floor_intCast, Int.floor_intCast]
    omega

theorem int_idx (z : ℤ) : a.real z = a.idx 0 z := by
  cases a <;> simp [idx, real]

theorem slot_succ (k : ℤ) (i : Fin n) :
    a.slot k (tj n ((i:ℕ) + 1)) =
      if a.rev then a.slot (k+1) i else tj n (((a.slot (k+1) i : Fin n) : ℕ) + 1) := by
  rw [slot_turn]
  cases a with
  | keep => simp [idx, rev]
  | turn c => simp [slot, idx, rev, show c - ((i:ℕ) + 1) - k = c - (i:ℕ) - (k+1) by omega]

theorem tj_add (i j : ℤ) :
    tj n (((tj n i : Fin n) : ℕ) + j) = tj n (i + j) := by
  apply Fin.ext
  change (((((i % n).toNat : ℕ) : ℤ) + j) % n).toNat = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := NeZero.pos n; omega)),Int.emod_add_emod]
  rfl

theorem slot_low (k : ℤ) (i : Fin n) :
    a.slot k i = if a.rev then tj n (((a.slot (k+1) i : Fin n) : ℕ) + 1)
      else a.slot (k+1) i := by
  cases a with
  | keep => simp [rev]
  | turn c =>
    simp only [rev, if_true, slot, idx, tj_add]
    congr 1
    omega
end Sign

structure Motion where
  x : Sign
  y : Sign
  t : Sign

namespace Motion
variable (m : Motion) {d J : ℕ} [NeZero d] [NeZero J]

def site (p : Site) : Site := (m.x.idx 0 p.1, m.y.idx 0 p.2)
def cell (z : Cell) : Cell := (m.site z.1, m.t.idx 1 z.2)
def point (p : Site × ℝ) : Site × ℝ := (m.site p.1, m.t.real p.2)
def pl (p : Pl d) : Pl d := (m.x.slot 0 p.1, m.y.slot 0 p.2)
def base (z : Pl d × Fin J) : Pl d × Fin J := (m.pl z.1, m.t.slot 1 z.2)
def off (o : Option (Fin 3)) (k : Fin 3) : ℤ := if o = some k then 1 else 0
def rc (z : RC d J) : RC d J :=
  (((m.x.slot (off z.2 0) z.1.1.1, m.y.slot (off z.2 1) z.1.1.2),
    m.t.slot (1 + off z.2 2) z.1.2), z.2)

@[simp] theorem site_site (p : Site) : m.site (m.site p) = p := by simp [site]
@[simp] theorem cell_cell (z : Cell) : m.cell (m.cell z) = z := by simp [cell]
@[simp] theorem point_point (p : Site × ℝ) : m.point (m.point p) = p := by simp [point]
@[simp] theorem pl_pl (p : Pl d) : m.pl (m.pl p) = p := by simp [pl]
@[simp] theorem base_base (z : Pl d × Fin J) : m.base (m.base z) = z := by simp [base]
@[simp] theorem rc_rc (c : RC d J) : m.rc (m.rc c) = c := by simp [rc]

theorem inj_rc : Function.Injective (m.rc (d:=d) (J:=J)) :=
  Function.Involutive.injective m.rc_rc
theorem inj_base : Function.Injective (m.base (d:=d) (J:=J)) :=
  Function.Involutive.injective m.base_base

theorem pl_tp (p : Site) : m.pl (tp d p) = tp d (m.site p) := by
  change (m.x.slot 0 (tj d p.1), m.y.slot 0 (tj d p.2)) =
    (tj d (m.x.idx 0 p.1), tj d (m.y.idx 0 p.2))
  simp only [Sign.slot_turn]

theorem base_cell (z : Cell) : m.base (tp d z.1, tj J z.2) =
    (tp d (m.cell z).1, tj J (m.cell z).2) := by
  simp only [base, cell, pl_tp, Sign.slot_turn]

@[simp] theorem rc_none (z : Pl d × Fin J) : m.rc (z, none) = (m.base z, none) := by
  simp [rc, off, base, pl]

/-- The integer branch is a time midpoint, with the lower cell's index.
This is an exact identity, also on the seam. -/
theorem rc_cellR (p : Pl d) (t : ℝ) :
    m.rc (cellR (J:=J) (p,t)) = cellR (m.pl p,m.t.real t) := by
  unfold cellR
  simp only [m.t.int_iff]
  by_cases h : Int.fract t = 0
  · rw [if_pos h, if_pos h, m.t.station_floor h]
    simp [rc, off, pl]
  · rw [if_neg h, if_neg h, m.t.open_floor h]
    simp [base]
end Motion
end FH.P84S
#print axioms FH.P84S.Sign.slot_turn
#print axioms FH.P84S.Sign.slot_succ
#print axioms FH.P84S.Sign.slot_low
#print axioms FH.P84S.Motion.rc_rc
#print axioms FH.P84S.Motion.base_cell
#print axioms FH.P84S.Motion.rc_cellR
