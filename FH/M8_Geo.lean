/-
Geometry and uniform size bounds on the elementary cells of D.7.
-/
import FH.T8_Pot
import FH.L8_Coarse
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

open FH.QG FH.Fin FH.T8
variable {Pal : Palette} {c : DConst} {a : Face → ℝ}

structure Size (P : Params) (Q : Box) : Prop where
  last : lastLevel P.B Q.s = 0
  side : 8192 ≤ Q.s
  l1 : 16 ≤ Q.L1
  l2 : 16 ≤ Q.L2
  len : 1 ≤ Q.len
  fit : (P.B : ℝ) / 2 ≤ Q.len
  rect : R7.Rect Q.sites (6 * P.B)
  low : Q.s ^ 2 / 2 ≤ (Q.sites.card : ℝ)
  cap : Q.sites.card ≤ 9 * P.B ^ 2
  vol : Q.vol ≤ 27 * (P.B : ℝ) ^ 3

theorem size (hd : D1 P c) (hn : Near c Q) (hs : (P.B : ℝ) ≤ Q.s) (hs' : Q.s < 2 * P.B) :
    Size P Q := by
  have H := kn_le hd ((B8 hd).trans hs) hs
  have b := B8 hd
  have hB : 0 < P.B := by
    have : (0:ℝ) < P.B := by linarith
    exact_mod_cast this
  have last : lastLevel P.B Q.s = 0 := by
    by_contra neq
    have two : (2 : ℝ) ≤ 2 ^ lastLevel P.B Q.s := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ lastLevel P.B Q.s by omega)
    have h := (lastLevel_spec P.B Q.s hB hs).1
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨xl,xu⟩ := abs_le.mp hn.2.1
  obtain ⟨yl,yu⟩ := abs_le.mp hn.2.2.1
  obtain ⟨tl,tu⟩ := abs_le.mp hn.2.2.2
  have lo1 : 16 ≤ Q.L1 := by
    have : (16:ℝ) ≤ Q.L1 := by linarith
    exact_mod_cast this
  have lo2 : 16 ≤ Q.L2 := by
    have : (16:ℝ) ≤ Q.L2 := by linarith
    exact_mod_cast this
  have up1 : Q.L1 ≤ 3 * P.B := by
    have : (Q.L1 : ℝ) ≤ 3 * P.B := by linarith
    exact_mod_cast this
  have up2 : Q.L2 ≤ 3 * P.B := by
    have : (Q.L2 : ℝ) ≤ 3 * P.B := by linarith
    exact_mod_cast this
  have card : Q.sites.card = Q.L1 * Q.L2 := by
    unfold Box.sites; rw [Finset.card_product,Int.card_Ico,Int.card_Ico]; simp
  have cap : Q.sites.card ≤ 9 * P.B ^ 2 := by
    rw [card]; exact (Nat.mul_le_mul up1 up2).trans_eq (by ring)
  refine ⟨last,b.trans hs,lo1,lo2,by linarith,by linarith,
    ⟨Q.x1,Q.x2,Q.L1,Q.L2,by omega,by omega,by omega,rfl⟩,?_,cap,?_⟩
  · rw [card,Nat.cast_mul]
    have p : 0 ≤ 7 * Q.s / 8 := by linarith
    have m := mul_le_mul (show 7 * Q.s / 8 ≤ Q.L1 by linarith)
      (show 7 * Q.s / 8 ≤ Q.L2 by linarith) p (Nat.cast_nonneg (α:=ℝ) _)
    nlinarith [sq_nonneg Q.s]
  · rw [←R7.sites_card]
    have lo : (Q.sites.card:ℝ) ≤ 9 * (P.B:ℝ) ^ 2 := by exact_mod_cast cap
    exact (mul_le_mul lo (show Q.len ≤ 3 * P.B by linarith) Q.hlen.le (by positivity)).trans_eq (by ring)

theorem Size.big (h : Size P Q) : 16 ≤ Q.sites.card := by
  have : (16:ℝ) ≤ Q.sites.card := by nlinarith [h.side,h.low]
  exact_mod_cast this

theorem Size.cost (h : Size P Q) : moves Q.sites.card (6 * P.B) ≤ moves (9 * P.B ^ 2) (6 * P.B) := by
  have := h.cap;unfold moves; gcongr

end FH.M8
