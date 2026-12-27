/-
  Exterior copies of cut events. The Boolean σ on a copy is true
  on the positive side of the block, hence false on the positive side
  of the adjacent shell cell. There are exactly 2 b² copies per event.
-/
import FH.SH_BFrame
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset
variable {Q : Box} {m b : ℕ} {r : CellRec} {u : N3} {S : Rid b r → ℝ}

def rod (h : Bool) (x y t : ℕ) : N3 := if h then ![x,y,t] else ![y,x,t]
def trans (h : Bool) (i1 i2 : ℕ) : ℕ := if h then i2 else i1
def facet (e : CutEv) (h : Bool) := if h then e.fhi else e.flo
def half (e : CutEv) (h : Bool) (t : ℝ) := if h then e.actHi t else e.actLo t
theorem half_face (e : CutEv) (h : Bool) (t : ℝ) : (half e h t).f = facet e h := by cases h <;> rfl

variable (j : Rid b r)
def sign := j.1.2.2
def cut := r.ev j.2
def atRod (x : ℕ) := rod (cut j).hor x (j.1.1 + 1) (j.1.2.1 + 1)
def shell := atRod j (if sign j then b + 1 else 0)
def lower := atRod j (if sign j then b else 0)
def upper := atRod j (if sign j then b + 1 else 1)
def blockLoc := atRod j (if sign j then b else 1)
def shellFace := facet (cut j) (!sign j)

theorem t_rod (x : ℕ) : atRod j x 2 = (j.1.2.1 : ℕ) + 1 := by
  unfold atRod rod; split <;> rfl
theorem shell_mem : shell j ∈ skin (b + 2) := by
  rw [mem_skin]
  have hy := j.1.1.isLt
  have ht := j.1.2.1.isLt
  unfold shell atRod rod
  split <;> split
  · exact ⟨by intro i; fin_cases i <;> simp <;> omega, 0, by simp⟩
  · exact ⟨by intro i; fin_cases i <;> simp <;> omega, 0, by simp⟩
  · exact ⟨by intro i; fin_cases i <;> simp <;> omega, 1, by simp⟩
  · exact ⟨by intro i; fin_cases i <;> simp <;> omega, 1, by simp⟩

theorem shell_front : Front b (shell j) (shellFace j) := by
  have hy := j.1.1.isLt
  have ht := j.1.2.1.isLt
  cases h : (cut j).hor <;> cases hs : sign j
    <;> simp [shell, atRod, rod, shellFace, facet, hs, h, CutEv.fhi, CutEv.flo, Front, Rim, axis, pos, Face.opp]
    <;> intro i <;> fin_cases i <;> simp <;> omega

theorem block_inner : blockLoc j ∈ inner (b + 2) := by
  have hy := j.1.1.isLt
  have ht := j.1.2.1.isLt
  rw [mem_inner]
  intro i
  unfold blockLoc atRod rod
  split <;> split <;> fin_cases i <;> simp <;> omega

theorem lower_eq (h : sign j = true) : lower j = blockLoc j ∧ upper j = shell j := by
  simp [lower, upper, blockLoc, shell, h]
theorem upper_eq (h : sign j = false) : lower j = shell j ∧ upper j = blockLoc j := by
  simp [lower, upper, blockLoc, shell, h]

def leftPiece : Pieces b := if sign j then none else some (sk (shell_mem j))
def rightPiece : Pieces b := if sign j then some (sk (shell_mem j)) else none
theorem not_equal : leftPiece j ≠ rightPiece j := by
  unfold leftPiece rightPiece; split <;> simp

/-- The coordinates of the actual copy inside the b × b × b block. -/
def coord : Ix :=
  let x := if sign j then b - 1 else 0
  if (cut j).hor then (x, j.1.1, j.1.2.1) else (j.1.1, x, j.1.2.1)
theorem coord_mem : coord j ∈ II b b b := by
  have hy := j.1.1.isLt
  have ht := j.1.2.1.isLt
  rw [mem_II]
  simp only [coord]; split_ifs <;> dsimp only <;> omega
theorem block_coord : blockLoc j = ![(coord j).1 + 1, (coord j).2.1 + 1, (coord j).2.2 + 1] := by
  have hb := j.1.1.isLt
  have eq : b - 1 + 1 = b := by omega
  cases h : (cut j).hor <;> cases hs : sign j <;> simp [blockLoc, coord, atRod, rod, h, hs, eq]
theorem coord_out_hi (h : sign j = true) : outHi b b r (coord j) j.2 := by
  have hb := j.1.1.isLt
  have eq : b - 1 + 1 = b := by omega
  change if (cut j).hor then _ else _
  cases hh : (cut j).hor <;> simp [coord, h, hh, eq]
theorem coord_out_lo (h : sign j = false) : outLo r (coord j) j.2 := by
  change if (cut j).hor then _ else _
  cases hh : (cut j).hor <;> simp [coord, h, hh]

def delta (Q : Box) (m : ℕ) (j : Rid b r) := Q.t0 + ((j.1.2.1 : ℕ) + 1 : ℕ) * (m : ℝ) - r.y.2
def rawLo (Q : Box) (m : ℕ) (j : Rid b r) := (cut j).lo + (cut j).len / 4 + delta Q m j
def localTime (Q : Box) (m : ℕ) (S : Rid b r → ℝ) (j : Rid b r) := S j - delta Q m j
def FitsRaw (Q : Box) (m : ℕ) (S : Rid b r → ℝ) :=
  ∀ j, localTime Q m S j ∈ (cut j).mid

theorem fits_pick {U : Type} {Pal : Palette} {lo : U → ℝ} {s : All U b r → ℝ}
    (h : Pick (Sum.elim lo (rawLo Q m)) (wlen Pal) (width Pal m) ∅ s) :
    FitsRaw Q m (fun j => s (.inr j)) := by
  intro i
  have hi := h.slot (.inr i)
  change rawLo Q m i ≤ s (.inr i) ∧ s (.inr i) ≤ rawLo Q m i + (cut i).len / 2 at hi
  simp only [rawLo] at hi
  simp only [CutEv.mid, localTime, Set.mem_Icc]
  constructor <;> linarith

def refAt (hb : 0 < b) (r : CellRec) (i1 i2 i3 : ℕ) (h : Bool) (k : Fin r.n) : Rid b r :=
  ((⟨trans (r.ev k).hor i1 i2 % b, Nat.mod_lt _ hb⟩, ⟨i3 % b, Nat.mod_lt _ hb⟩, h), k)
def tt (Q : Box) (m : ℕ) (hb : 0 < b) (S : Rid b r → ℝ) (i1 i2 i3 : ℕ) (h : Bool) (k : Fin r.n) :=
  localTime Q m S (refAt hb r i1 i2 i3 h k)
theorem times (hs : FitsRaw Q m S) (hb : 0 < b) (i1 i2 i3 : ℕ) (h : Bool) :
    tt Q m hb S i1 i2 i3 h ∈ r.times :=
  fun k => hs (refAt hb r i1 i2 i3 h k)

def wallT (Q : Box) (m : ℕ) (hb : 0 < b) (S : Rid b r → ℝ) (u : N3) (h : Bool) :=
  tt Q m hb S (u 0 - 1) (u 1 - 1) (u 2 - 1) (!h)
theorem tt_at (hb : 0 < b) (Q : Box) (m : ℕ) (S : Rid b r → ℝ) :
    tt Q m hb S (coord j).1 (coord j).2.1 (coord j).2.2 (sign j) j.2 = localTime Q m S j := by
  apply congrArg (localTime Q m S)
  refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl)) rfl
  · cases h : (r.ev j.2).hor <;> simp [refAt, trans, coord, cut, h, Nat.mod_eq_of_lt j.1.1.isLt]
  · cases h : (r.ev j.2).hor <;> simp [refAt, coord, cut, h, Nat.mod_eq_of_lt j.1.2.1.isLt]

theorem wall_at (hb : 0 < b) (Q : Box) (m : ℕ) (S : Rid b r → ℝ) :
    wallT Q m hb S (shell j) (!sign j) j.2 = localTime Q m S j := by
  unfold wallT
  rw [Bool.not_not]
  apply congrArg (localTime Q m S)
  refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl)) rfl
  · cases h : (r.ev j.2).hor <;> simp [refAt, trans, shell, atRod, rod, cut, h, Nat.mod_eq_of_lt j.1.1.isLt]
  · cases h : (r.ev j.2).hor <;> simp [refAt, shell, atRod, rod, cut, h, Nat.mod_eq_of_lt j.1.2.1.isLt]

#print axioms shell_front
#print axioms fits_pick
#print axioms times
#print axioms wall_at
end FH.QG.SH.B
