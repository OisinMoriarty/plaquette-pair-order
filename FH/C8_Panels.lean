/-
Coordinate description of a fitted core. The internal planes and all intervals are the same in shells of arbitrary allowed aspect ratio.
-/
import FH.C8_Source
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}


def InBand (n i : ℕ) := 2 ≤ i ∧ i < n-2
def Between (l u : ℤ) (x : ℤ) := l ≤ x ∧ x < u

theorem unitR (Q V : Box) (k i : ℕ) : i * (grid Q V k).R = i := Nat.mul_one i

theorem c0 (Q V : Box) (k : ℕ) (u : N3) :
    (cell Q V k u).x1 = X Q V k (u 0) ∧ (cell Q V k u).x2 = Y Q V k (u 1) ∧
      (cell Q V k u).t0 = Z Q V k (u 2) := by simp [cell,grid,Gd.bx]

namespace Fit
variable (g : Fit c Q V k)
local notation "C" => (coreBox V k g.big)
local notation "Wo" => (cell Q V k u)
include g

theorem bounds :
    ((C).x1 = X Q V k 2 ∧ (C).x1 + (C).L1 = X Q V k (2^k-2)) ∧
    ((C).x2 = Y Q V k 2 ∧ (C).x2 + (C).L2 = Y Q V k (2^k-2)) ∧
    (C).t0 = Z Q V k 2 ∧ (C).t1 = Z Q V k (2^k-2) := by
  have hn := g.num
  have hx := bx_x (lo := start (2^k) none) (hi := stop (2^k) none) (ph := V.ph)
    (s := (C).s) g.ok ((fam (by omega : 5 ≤ 2^k)).lt none (mem_univ _))
  rw [← box_core Q]
  simp only [unitR] at hx
  exact ⟨⟨rfl,hx.1⟩,⟨rfl,hx.2.1⟩,rfl,hx.2.2.2⟩

theorem x_strict {l i : ℕ} (hl : l < i) (hi : i ≤ 2 ^ k) : X Q V k l < X Q V k i :=
  (Int.cast_lt (R:=ℝ)).mp (by simpa only [unitR] using g.ok.lt 0 hl hi)

theorem y_strict {l i : ℕ} (hl : l < i) (hi : i ≤ 2 ^ k) : Y Q V k l < Y Q V k i :=
  (Int.cast_lt (R:=ℝ)).mp (by simpa only [unitR] using g.ok.lt 1 hl hi)

theorem t_strict {l i : ℕ} (hl : l < i) (hi : i ≤ 2 ^ k) : Z Q V k l < Z Q V k i :=
  by simpa only [unitR] using g.ok.lt 2 hl hi

theorem in_band {x : ℝ} {i : ℕ} (axis : Fin 3) (hi : i < 2^k)
    (l : (grid Q V k).P axis i ≤ x) (r : x < (grid Q V k).P axis (i+1)) :
    ((grid Q V k).P axis 2 ≤ x ∧ x < (grid Q V k).P axis (2^k - 2)) ↔ InBand (2^k) i := by
  have hn := g.num
  have H (b : ℕ) (hb : b ≤ 2^k) := loc g.ok axis (y:=x) hi hb
  have a := H 2 (by omega)
  have b := H (2^k-2) (by omega)
  simp only [unitR] at a b
  exact and_congr (a l r).1 (b l r).2

theorem band_x {i : ℕ} {z : ℤ} (hi : i < 2^k) (hl : X Q V k i ≤ z)
    (hr : z < X Q V k (i+1)) :
    Between (C).x1 ((C).x1+(C).L1) z ↔ InBand (2^k) i := by
  have b := g.bounds.1
  unfold Between
  rw [b.2,b.1]
  have h : (((X Q V k 2:ℤ):ℝ) ≤ z ∧ (z:ℝ) < X Q V k (2^k-2)) ↔ InBand (2^k) i :=
    g.in_band (x:=(z:ℝ)) 0 hi (Int.cast_le.mpr hl) (Int.cast_lt.mpr hr)
  exact_mod_cast h

theorem band_y {i : ℕ} {z : ℤ} (hi : i < 2^k) (hl : Y Q V k i ≤ z)
    (hr : z < Y Q V k (i+1)) :
    Between (C).x2 ((C).x2+(C).L2) z ↔ InBand (2^k) i := by
  have b := g.bounds.2.1
  unfold Between
  rw [b.2,b.1]
  have h : (((Y Q V k 2:ℤ):ℝ) ≤ z ∧ (z:ℝ) < Y Q V k (2^k-2)) ↔ InBand (2^k) i :=
    g.in_band (x:=(z:ℝ)) 1 hi (Int.cast_le.mpr hl) (Int.cast_lt.mpr hr)
  exact_mod_cast h

theorem band_t {i : ℕ} (hi : i < 2^k) (hl : Z Q V k i ≤ t)
    (hr : t < Z Q V k (i+1)) :
    ((C).t0 ≤ t ∧ t < (C).t1) ↔ InBand (2^k) i := by
  rw [g.bounds.2.2.1,g.bounds.2.2.2]
  exact g.in_band 2 hi hl hr

theorem cell_x (hu : ∀ i, u i < 2 ^ k) :
    x ∈ (Wo).sites ↔ (X Q V k (u 0) ≤ x.1 ∧ x.1 < X Q V k (u 0+1)) ∧
    (Y Q V k (u 1) ≤ x.2 ∧ x.2 < Y Q V k (u 1+1)) := by
  simpa only [unitR] using mem_bx (s:=size V k) (ph:=V.ph) (x:=x) (lo:=u) (hi:=fun i => u i+1) g.ok (fun i => ⟨Nat.lt_succ_self _,hu i⟩)

theorem touch_time (hu : ∀ i, u i < 2^k) (h1 : (Wo).t0 ≤ t) (h2 : t < (Wo).t1)
    (hc : (C).t0 ≤ t ∧ t < (C).t1) : InBand (2^k) (u 2) := by
  rw [(g.ends hu).2.2.2] at h2
  rw [(c0 Q V k u).2.2] at h1
  exact (g.band_t (hu 2) h1 h2).mp hc

end Fit
end FH.C8
#print axioms FH.C8.Fit.touch_time
