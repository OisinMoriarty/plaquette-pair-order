/-
Balanced real flows for D.7(2). The mismatch common to all eight children is controlled by conservation. The remaining error for integer balancing is bounded independently of the side length.
-/
import FH.L8_Wall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

def refFlow (P : Params) (Q : Box) (e : E12) : ℝ :=
  if e.1 = 2 then P.ν * (QG.ch Q (e.2.1, e.2.2, 0)).sites.card else 0

def mid (a : Face → ℝ) (d : Fin 3) : ℝ :=
  if d = 0 then (a .x1hi - a .x1lo) / 2
  else if d = 1 then (a .x2hi - a .x2lo) / 2
  else (a .thi - a .tlo) / 2

def trial (P : Params) (Q : Box) (a : Face → ℝ) (e : E12) :=
  refFlow P Q e + mid a e.1 * (Q.s / 2) ^ 2

def common (Q : Box) (a : Face → ℝ) :=
  (a .x1lo + a .x1hi + a .x2lo + a .x2hi + a .tlo + a .thi) * (Q.s / 2) ^ 2 / 2

theorem mid_abs {A : ℝ} (ha : ∀ g, |a g| ≤ A) (d : Fin 3) : |mid a d| ≤ A := by
  have pair : ∀ g f, |(a g - a f) / 2| ≤ A := fun g f => by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [ha g, ha f, abs_sub (a g) (a f)]
  unfold mid
  split_ifs <;> exact pair _ _

theorem out_trial (h : Big Q) (v : V8) :
    out (trial P Q a) v =
      (if v.2.2 = 0 then P.ν * (QG.ch Q v).sites.card else -(P.ν * (QG.ch Q v).sites.card)) +
      common Q a - (a (fx v) + a (fy v) + a (ft v)) * (Q.s / 2) ^ 2 := by
  have sc : (QG.ch Q (v.1,v.2.1,0)).sites = (QG.ch Q v).sites := by
    ext x; rw [mem_ch h, mem_ch h]
  unfold out trial refFlow mid
  rw [sc]
  norm_num only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide, one_ne_zero,
    if_false, if_true, zero_add]
  unfold fx fy ft common
  split_ifs <;> ring

theorem residue (h : Big Q) (hr : Rok Q lam) (hB : 0 < P.B) (hs : 2 * (P.B : ℝ) ≤ Q.s)
    (reg : Regular Pal P Q lam a) (v : V8) :
    |(dem Q lam v : ℝ) - out (trial P Q a) v + common Q a| ≤ 12 := by
  have each : ∀ g, |flux P Q lam (emb v ⟨g, 0, 0, 0⟩) - a g * (Q.s / 2) ^ 2| ≤ 4 := fun g => by
    have mem : emb v ⟨g, 0, 0, 0⟩ ∈ allTiles P.B Q := emb_mem hB hs v (by
      unfold allTiles; exact Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _),
        mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩)
    have z := (reg.face g).r1 _ mem (emb_f v _)
    rw [emb_width] at z
    simpa [Tile.width, ch_s] using z
  rw [out_trial h]
  obtain ⟨x1,x2⟩ := abs_le.mp (each (fx v))
  obtain ⟨y1,y2⟩ := abs_le.mp (each (fy v))
  obtain ⟨t1,t2⟩ := abs_le.mp (each (ft v))
  have hd := dem_flux (P := P) h hr v
  apply abs_le.mpr
  constructor <;> linarith

theorem out_zero (f : E12 → ℝ) : ∑ v, out f v = 0 := by
  simp_rw [← out_dv]
  rw [outflow]
  simp

theorem balance (h : Big Q) (hr : Rok Q lam) (hB : 0 < P.B) (hs : 2 * (P.B : ℝ) ≤ Q.s)
    (reg : Regular Pal P Q lam a) {A : ℝ} (ha : ∀ g, |a g| ≤ A) :
    ∃ f : E12 → ℤ, (∀ v, out f v = dem Q lam v) ∧
      ∀ e, |(f e : ℝ) - refFlow P Q e| ≤ A * (Q.s / 2) ^ 2 + 193 := by
  have hz := dem_zero h hr reg.net
  have hz' : ∑ v, (dem Q lam v : ℝ) = 0 := by exact_mod_cast hz
  have H := residue h hr hB hs reg
  have cm : |common Q a| ≤ 12 := by
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V8)) => H v)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz', out_zero] at hsum
    norm_num [Finset.sum_const, nsmul_eq_mul, abs_mul] at hsum
    linarith
  have res : ∀ v, |(dem Q lam v : ℝ) - out (trial P Q a) v| ≤ 24 := fun v => by
    obtain ⟨p,q⟩ := abs_le.mp (H v)
    obtain ⟨l,r⟩ := abs_le.mp cm
    apply abs_le.mpr; constructor <;> linarith
  obtain ⟨f, f1, f2'⟩ := bal8 (dem Q lam) hz (trial P Q a)
  refine ⟨f, f1, fun e => ?_⟩
  have err : |(f e : ℝ) - trial P Q a e| ≤ 193 := by
    refine (f2' e).trans ?_
    have := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V8)) => res v
    norm_num [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have target : |trial P Q a e - refFlow P Q e| ≤ A * (Q.s / 2) ^ 2 := by
    rw [trial, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg (Q.s / 2))]
    exact mul_le_mul_of_nonneg_right (mid_abs ha _) (sq_nonneg _)
  linarith [abs_sub_le (f e : ℝ) (trial P Q a e) (refFlow P Q e)]

end FH.L8
