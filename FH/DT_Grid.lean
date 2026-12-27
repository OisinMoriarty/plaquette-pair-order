/-
A rectangular lattice on the actual torus. The time mesh can have any positive number of cells. The phase ranges over one time cell.
-/
import FH.DT_Project
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

abbrev XY (m : ℕ) := ZMod m × ZMod m
abbrev Grid (m L : ℕ) := XY m × ZMod L

def coord (m : ℕ) (x : Site) : XY m := (x.1,x.2)
def origin (p : XY m) : Site := ((p.1.val:ℤ),(p.2.val:ℤ))
def dir (m : ℕ) (b : Bool) : XY m := if b then (1,0) else (0,1)
def d (m L : ℕ) (b : Bool) : Grid m L := (dir m b,0)
def vert (m L : ℕ) : Grid m L := (0,1)

theorem coord_origin (p : XY m) : coord m (origin p) = p := by simp [coord,origin]
theorem origin_coord (x : Site) : origin (coord m x) = FHG.redT m x := by
  exact Prod.ext (ZMod.val_intCast x.1) (ZMod.val_intCast x.2)
theorem red_at (x : Site) (p : XY m) : FHG.redT m x = origin p ↔ coord m x = p := by
  rw [← origin_coord]
  exact ⟨fun e => by simpa only [coord_origin] using congrArg (coord m) e,
    fun e => by rw [e]⟩
theorem coord_nbr (x : Site) (b : Bool) : coord m (nbr x b) = coord m x + dir m b := by
  cases b <;> simp [coord,nbr,dir]
theorem red_coord (x : Site) : coord m (FHG.redT m x) = coord m x := by
  rw [← origin_coord,coord_origin]

def dt (m L : ℕ) := (m:ℝ)/L
theorem positive (m L : ℕ) [NeZero m] [NeZero L] : 0 < dt m L := by
  have h := NeZero.pos m
  have h' := NeZero.pos L
  unfold dt
  positivity
theorem period (m L : ℕ) [NeZero L] : (L:ℝ)*dt m L = m := by
  have h := NeZero.pos L
  unfold dt
  field_simp

def time (m L : ℕ) (t : ℝ) (i : ℕ) := t + (i:ℝ)*dt m L
def slot (m L : ℕ) (t u : ℝ) : ZMod L := (⌊(u-t)/dt m L⌋ : ℤ)
def Clear (m L : ℕ) (t : ℝ) (h : THist) : Prop :=
  ∀ e ∈ h.2, ∀ i < L, e.1 ≠ time m L t i

theorem time_add (m L : ℕ) (t : ℝ) (i k : ℕ) :
    time m L t (i+k) = time m L t i + k*dt m L := by
  simp [time,add_mul,add_assoc]
theorem time_zero (m L : ℕ) (t : ℝ) : time m L t 0 = t := by simp [time]
theorem time_L (m L : ℕ) [NeZero L] (t : ℝ) : time m L t L = t+m := by rw [time,period]
theorem time_strict (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) : StrictMono (time m L t) := by
  intro i j hij
  unfold time
  have := positive m L
  gcongr

theorem in_time (a : t ∈ Set.Ico 0 (dt m L)) (hi : i < L) :
    time m L t i ∈ Set.Ico 0 (m:ℝ) := by
  have r : (i:ℝ)+1 ≤ L := by exact_mod_cast hi
  constructor
  · exact a.1.trans ((time_zero m L t).symm.le.trans ((time_strict m L t).monotone (Nat.zero_le _)))
  · have s := mul_le_mul_of_nonneg_right r (positive m L).le
    rw [period] at s
    unfold time
    linarith [a.2]

theorem slot_lift (m L : ℕ) [NeZero m] [NeZero L] (t o u : ℝ) :
    slot m L t (liftR m o u) = slot m L t u := by
  let k := ⌊(u-o)/m⌋
  have e : (liftR m o u - t)/dt m L = (u-t)/dt m L - ((L:ℤ)*k:ℤ) := by
    push_cast
    apply (div_eq_iff (positive m L).ne').2
    rw [sub_mul,div_mul_cancel₀ _ (positive m L).ne',mul_right_comm (L:ℝ),period]
    unfold liftR k
    ring
  rw [slot,slot,e,Int.floor_sub_intCast]
  push_cast
  simp

theorem slot_iff (a : u ∈ Set.Ico (time m L t k) (time m L t (k+L)))
    (hi : k ≤ i) (hi' : i < k+L) :
    slot m L t u = i ↔ u ∈ Set.Ico (time m L t i) (time m L t (i+1)) := by
  let y := ⌊(u-t)/dt m L⌋
  have cut (n : ℕ) : (n:ℤ) ≤ y ↔ time m L t n ≤ u := by
    rw [Int.le_floor,(le_div_iff₀ (positive m L)),time]
    push_cast
    constructor <;> intro <;> linarith
  have b₀ := (cut k).2 a.1
  have b₁ : y < ((k+L:ℕ):ℤ) := lt_of_not_ge fun e => a.2.not_ge ((cut _).1 e)
  have e : slot m L t u = i ↔ y = (i:ℤ) := by
    change (y : ZMod L) = (i:ZMod L) ↔ _
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · rintro ⟨z,hz⟩
      have dL : (0:ℤ) < L := by exact_mod_cast NeZero.pos L
      rcases lt_trichotomy z 0 with neg|rfl|pos
      · have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) dL.le
        omega
      · omega
      · have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ z by omega) dL.le
        omega
    · intro eq
      rw [eq,sub_self]
      exact dvd_zero _
  rw [e,Set.mem_Ico,← cut,← not_le,← cut]
  omega

end Net
end FH.DT
#print axioms FH.DT.Net.slot_iff
#print axioms FH.DT.Net.slot_lift

