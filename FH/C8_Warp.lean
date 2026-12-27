/-
Keep the virtual planes at every internal index while displacing the two outer faces. Each interval has at most one displaced endpoint.
-/
import FH.C8_Index
import FH.QF_Planes
import FH.SH_BPrefix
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


def warp {α : Type} (a b : α) (n : ℕ) (g : ℕ → α) (i : ℕ) :=
  if i = 0 then a else if i = n then b else g i

@[simp] theorem warp_lo {α : Type} (a b : α) (n : ℕ) (g : ℕ → α) : warp a b n g 0 = a := if_pos rfl
@[simp] theorem warp_hi {α : Type} (a b : α) {n : ℕ} (hn : 0 < n) (g : ℕ → α) :
    warp a b n g n = b := by simp [warp,hn.ne']

theorem warp_in {α : Type} (a b : α) (g : ℕ → α) (hi : 0 < i) (hi' : i < n) :
    warp a b n g i = g i := by simp [warp,hi.ne',hi'.ne]

theorem warp_dist {α : Type} (p : α → ℝ) (a b : α) (g : ℕ → α) {D K r : ℝ}
    (hn : 2 ≤ n) (hi : i < n) (hK : 0 ≤ K)
    (ha : |p (g 0) - p a| ≤ K) (hb : |p (g n) - p b| ≤ K)
    (hr : |p (g (i+1)) - p (g i) - r| ≤ D) :
    |p (warp a b n g (i+1)) - p (warp a b n g i) - r| ≤ D + K := by
  rw [abs_le] at ha hb hr ⊢
  by_cases h : i = 0
  · subst i
    rw [warp_lo,warp_in _ _ _ (by omega) (by omega)]
    constructor <;> linarith
  rw [warp_in _ _ _ (by omega) hi]
  by_cases ht : i + 1 = n
  · rw [ht,warp_hi _ _ (by omega)]; rw [ht] at hr
    constructor <;> linarith
  rw [warp_in _ _ _ (by omega) (by omega)]
  constructor <;> linarith

abbrev pxv (V : Box) := QG.SH.B.xp V
abbrev pyv (V : Box) := QG.SH.B.yp V
def X (Q V : Box) (k : ℕ) := warp Q.x1 (Q.x1 + Q.L1) (2 ^ k) (pxv V k)
def Y (Q V : Box) (k : ℕ) := warp Q.x2 (Q.x2 + Q.L2) (2 ^ k) (pyv V k)
def Z (Q V : Box) (k : ℕ) := warp Q.t0 Q.t1 (2 ^ k) (tplane V k)
def size (V : Box) (k : ℕ) := V.s / 2 ^ k
def grid (Q V : Box) (k : ℕ) : Gd := ⟨2 ^ k,1,![X Q V k,Y Q V k],Z Q V k⟩

/-- On either spatial axis the outer endpoints stay on the same lattice
as the translated virtual grid. -/
structure Fit (c : DConst) (Q V : Box) (k : ℕ) : Prop where
  big : 5 ≤ k
  near : Near c Q
  cube : V.IsNearCube 0
  same : Q.s = V.s
  room : 32 * c.k₀ ≤ size V k
  k0 : 1024 ≤ c.k₀
  ax : (b₀ : ℤ) ∣ Q.x1 - V.x1
  ay : (b₀ : ℤ) ∣ Q.x2 - V.x2
  xl : |(V.x1 : ℝ) - Q.x1| ≤ c.k₀ - 256
  xh : |((V.x1 : ℝ) + V.L1) - (Q.x1 + (Q.L1 : ℝ))| ≤ c.k₀ - 256
  yl : |(V.x2 : ℝ) - Q.x2| ≤ c.k₀ - 256
  yh : |((V.x2 : ℝ) + V.L2) - (Q.x2 + (Q.L2 : ℝ))| ≤ c.k₀ - 256
  tl : |V.t0 - Q.t0| ≤ c.k₀
  th : |V.t1 - Q.t1| ≤ c.k₀
namespace Fit
variable (h : Fit c Q V k)
include h

theorem num : 32 ≤ 2 ^ k := by
  calc (32 : ℕ) = 2 ^ 5 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h.big

theorem tall : 0 < size V k := by linarith [h.room,h.k0]

theorem wx (hi : i < 2 ^ k) :
    |(X Q V k (i+1) : ℝ) - X Q V k i - size V k| ≤ c.k₀ := by
  have hw := tile_width _ V.ph.up1 _ _ h.cube.1.1 h.cube.1.2.2.1 _ _ h.cube.2.1 k i hi
  push_cast at hw
  simp only [zero_div,add_zero] at hw
  have h' := h.num
  refine le_trans (warp_dist (fun x : ℤ => (x:ℝ)) Q.x1 (Q.x1+Q.L1) (pxv V k)
    (K := c.k₀ - 256) (by omega) hi (by linarith [h.k0]) ?_ ?_ hw.le) (by linarith)
  · simpa [pxv,QG.SH.B.xp,xp0] using h.xl
  · simpa [pxv,QG.SH.B.xp,xp1] using h.xh
theorem wy (hi : i < 2 ^ k) :
    |(Y Q V k (i+1) : ℝ) - Y Q V k i - size V k| ≤ c.k₀ := by
  have hw := tile_width _ V.ph.up2 _ _ h.cube.1.2.1 h.cube.1.2.2.2 _ _ h.cube.2.2.1 k i hi
  push_cast at hw
  simp only [zero_div,add_zero] at hw
  have h' := h.num
  refine le_trans (warp_dist (fun x : ℤ => (x:ℝ)) Q.x2 (Q.x2+Q.L2) (pyv V k)
    (K := c.k₀ - 256) (by omega) hi (by linarith [h.k0]) ?_ ?_ hw.le) (by linarith)
  · simpa [pyv,QG.SH.B.yp,xp0] using h.yl
  · simpa [pyv,QG.SH.B.yp,xp1] using h.yh

theorem wz (hi : i < 2 ^ k) :
    |Z Q V k (i+1) - Z Q V k i - size V k| ≤ c.k₀ := by
  have hv : V.len = V.s := sub_eq_zero.mp (abs_nonpos_iff.mp h.cube.2.2.2)
  have h' := h.num
  refine le_trans (warp_dist id Q.t0 Q.t1 (tplane V k) (K := c.k₀) (D := 0)
    (by omega) hi (by linarith [h.k0]) ?_ ?_ ?_) (by linarith)
  · simpa [tplane] using h.tl
  · simpa [tplane,Box.t1] using h.th
  · simp only [id,tplane,size,hv,Nat.cast_add,Nat.cast_one]
    rw [show V.t0 + V.s * ((i:ℝ)+1) / 2 ^ k - (V.t0 + V.s*i/2^k) - V.s/2^k = 0 by ring]
    simp
end Fit
end FH.C8
#print axioms FH.C8.Fit.wx
