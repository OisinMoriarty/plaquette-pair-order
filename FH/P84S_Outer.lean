/-
C.11(c). The two requested transformations on the original infinite chart.
The pin veto survives reversal using just the integer avoidance in RevSafe.
The raw floor filter on markers is not invariant, even on one cell.
-/
import FH.R6_Pref
open FHG FH.PA
noncomputable section
namespace FH.P84S

/-- Time reversal or one spatial reflection. -/
inductive Dir where
  | time
  | axis (x : Bool)
  deriving DecidableEq

namespace Dir
def cell : Dir → Cell → Cell
  | .time, z => (z.1, -z.2 - 1)
  | .axis b, z => (reflSite b z.1, z.2)
def hist : Dir → History → History
  | .time, h => h.grev
  | .axis b, h => h.grefl b
def point : Dir → Site × ℝ → Site × ℝ
  | .time, p => (p.1, -p.2)
  | .axis b, p => (reflSite b p.1, p.2)
def safe : Dir → History → Prop
  | .time, h => RevSafe h
  | .axis _, _ => True

variable (r : Dir)

@[simp] theorem cell_cell (z : Cell) : r.cell (r.cell z) = z := by
  rcases r with _ | (_ | _) <;> simp [cell, reflSite]
@[simp] theorem point_point (p : Site × ℝ) : r.point (r.point p) = p := by
  rcases r with _ | (_ | _) <;> simp [point, reflSite]

theorem dist (z w : Cell) : cdist (r.cell z) (r.cell w) = cdist z w := by
  rcases r with _ | (_ | _) <;> simp only [cell, reflSite, cdist, Bool.false_eq_true, if_true, if_false]
    <;> omega

theorem diam (X : Finset Cell) : cdiam (X.image r.cell) = cdiam X := by
  simp only [cdiam, Finset.sup_image, Function.comp_def, dist]

theorem cell_mem {X : Finset Cell} {z : Cell} :
    r.cell z ∈ X.image r.cell ↔ z ∈ X :=
  ⟨fun h => by
    obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h
    exact (Function.Involutive.injective r.cell_cell e) ▸ ha,
  Finset.mem_image_of_mem _⟩

end Dir

theorem floor_neg_nonint {t : ℝ} (h : ∀ n : ℤ, t ≠ n) : ⌊-t⌋ = -⌊t⌋ - 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  have lo := lt_of_le_of_ne (Int.floor_le t) (Ne.symm (h _))
  constructor <;> linarith [Int.lt_floor_add_one t]

theorem time_mem {t : ℝ} (h : ∀ n : ℤ, t ≠ n) (j : ℤ) :
    -t ∈ cellTime (-j - 1) ↔ t ∈ cellTime j := by
  change (_ ≤ _ ∧ _ < _) ↔ (_ ≤ _ ∧ _ < _)
  rw [← Int.floor_eq_iff, ← Int.floor_eq_iff, floor_neg_nonint h]
  omega

lemma pin_iff (X : Finset Cell) (h : History) :
    pinIn X h ↔ ∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, (u.x, ⌊a.t⌋) ∈ X := by
  constructor
  · rintro ⟨a,ha,p,u,hu,z,hz,e,ht⟩
    have ef := Int.floor_eq_iff.mpr ⟨ht.1,ht.2⟩
    exact ⟨a,ha,p,u,hu,by rw [ef,← e]; exact hz⟩
  · rintro ⟨a,ha,p,u,hu,hz⟩
    exact ⟨a,ha,p,u,hu,_,hz,rfl,Int.floor_le a.t,Int.lt_floor_add_one a.t⟩

theorem pin_time {h : History} (hi : ∀ a ∈ h.acts, ∀ j : ℤ, a.t ≠ j) (X : Finset Cell) :
    pinIn (X.image Dir.time.cell) h.grev ↔ pinIn X h := by
  rw [pin_iff, pin_iff]
  constructor
  · rintro ⟨a,ha,p,u,hu,hz⟩
    obtain ⟨a,ha0,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu0,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    change (u.x, ⌊-a.t⌋) ∈ X.image Dir.time.cell at hz
    rw [floor_neg_nonint (hi _ ha0)] at hz
    exact ⟨a,ha0,p,u,hu0,(Dir.time.cell_mem (z := (u.x,⌊a.t⌋))).mp hz⟩
  · rintro ⟨a,ha,p,u,hu,hz⟩
    refine ⟨_,List.mem_map_of_mem ha,p,_,List.mem_reverse.mpr (List.mem_map_of_mem hu),?_⟩
    change (u.x, ⌊-a.t⌋) ∈ X.image Dir.time.cell
    rw [floor_neg_nonint (hi _ ha)]
    exact Finset.mem_image_of_mem Dir.time.cell hz

theorem pin_axis (b : Bool) (h : History) (X : Finset Cell) :
    pinIn (X.image (Dir.axis b).cell) (h.grefl b) ↔ pinIn X h := by
  rw [pin_iff,pin_iff]
  constructor
  · rintro ⟨a,ha,p,u,hu,hz⟩
    obtain ⟨a,ha0,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu0,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,ha0,p,u,hu0,((Dir.axis b).cell_mem (z := (u.x,⌊a.t⌋))).mp hz⟩
  · rintro ⟨a,ha,p,u,hu,hz⟩
    exact ⟨_,List.mem_map_of_mem ha,p,_,List.mem_map_of_mem hu,Finset.mem_image_of_mem (Dir.axis b).cell hz⟩

theorem Dir.pin {r : Dir} {h : History} (hs : r.safe h) (X : Finset Cell) :
    pinIn (X.image r.cell) (r.hist h) ↔ pinIn X h := by
  cases r with
  | time => exact pin_time (show RevSafe h from hs).int X
  | axis b => exact pin_axis b h X

/-- An integer time pin really changes the veto if the integer condition is omitted. -/
theorem raw_pin :
    let h : History := ⟨fun _ => .e, [⟨0,[⟨(0,0),.e,.c⟩],true⟩]⟩
    let X : Finset Cell := {((0,0),0)}
    pinIn X h ∧ ¬ pinIn (X.image Dir.time.cell) h.grev := by
  norm_num [pinIn, Dir.cell, History.grev, Unit1.gtr, cellTime]

/-- The unrefined marker filter alone cannot give time reversal.
The missing marker lies outside every refined support with this hull. -/
theorem raw_station (d J : ℕ) [NeZero d] [NeZero J] :
    let X : Finset Cell := {((0,0),0)}
    FH.R6.mrX d J X [((0,0),0)] ≠ ∅ ∧
    FH.R6.mrX d J (X.image Dir.time.cell) [((0,0),0)] = ∅ := by
  norm_num [FH.R6.mrX, Dir.cell]

end FH.P84S
#print axioms FH.P84S.Dir.diam
#print axioms FH.P84S.Dir.pin
#print axioms FH.P84S.time_mem
#print axioms FH.P84S.raw_pin
#print axioms FH.P84S.raw_station
