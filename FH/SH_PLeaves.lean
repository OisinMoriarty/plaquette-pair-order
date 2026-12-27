/-
  Fill every leaf of a marked dyadic cut, including the minimum-width level when the tilt exceeds the prior test.
-/
import FH.SH_PBareLeaf
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}

def level (X : FHG.Fix3) (b : Fin 3 → ℝ) (u : ℝ) : Prop :=
  u = (mesh 0:ℝ) ∨ FHG.n3 b ≤ u ^ (-(X.X.P₀.γ + X.X.P₀.δ))

def rateC (X : FHG.Fix3) (C₀ K : ℝ) := plainC X.σ (FH.F8.budget X C₀ K) (toll X.X.P₀)

theorem rateC_nn (hX : X.Ok) (hC : 0 < C₀) (hK : 1 ≤ K) : 0 ≤ rateC X C₀ K :=
  plainC_nn hX.x.g11.1 (FH.F8.budget_pos hC hK X).le (toll_nn _)

theorem Setup.leaves (h : Setup rk X Cs ps c Cb C₀ K w) (hb : n3 b ≤ 1)
    (hB : Cb ≤ B) (hx : X.X.C₁ ≤ B) (hj : (mesh j:ℝ) ≤ w)
    (ht : level X b (mesh j)) (G : Graph) :
    Leaves rk c G (fixed c.P G b) j (main c.P B b) (FH.F8.budget X C₀ K) X.σ := by
  intro i hi V v eq
  have x := mesh_one i
  have x0 : 0 < (mesh i:ℝ) := by linarith
  have ij : (mesh i:ℝ) ≤ mesh j := by exact_mod_cast mesh_mono hi
  by_cases hs : (mesh i:ℝ) < 3/2*c.Df
  · exact h.bare_leaf hs (ij.trans hj) x v.lg hb hB G
  have a : (mesh 0:ℝ) < 3/2*c.Df := by norm_num [mesh,b₀]; linarith [h.df]
  have ni : i ≠ 0 := by rintro rfl;exact hs a
  have nj : (mesh j:ℝ) ≠ mesh 0 := by intro he; rw [he] at ij; exact hs (ij.trans_lt a)
  have tilt := tilt_test h.ok (mesh_one j) (ht.resolve_left nj) c.H
  obtain ⟨sq,l1,l2,len⟩ := eq.resolve_left ni
  have vol : V.vol = (mesh i:ℝ)^3 := by unfold Box.vol;rw [l1,l2,len];ring
  exact ((h.smaller (x0.trans_le ij) hj).prior_leaf sq v.side (le_of_not_gt hs) ij tilt G).mono
    (exact_num (P:=c.P) x vol h.c0 h.k1 h.ok h.same.2.2.1 hx b)

theorem Setup.at_level (h : Setup rk X Cs ps c Cb C₀ K w) (hb : n3 b ≤ 1)
    (hB : Cb ≤ B) (hx : X.X.C₁ ≤ B) (hj : (mesh j:ℝ) ≤ w)
    (ht : level X b (mesh j)) (G : Graph) (hq : Large Q (mesh j)) (hs : (mesh j:ℝ) ≤ s) :
    Bound rk c G (fixed c.P G b) Q s
      (dens (main c.P B b) (rateC X C₀ K) X.σ (mesh j) * Q.vol) := by
  have hh := (h.leaves hb hB hx hj ht G).dyadic h.paper (fixed_add _ _ _) (fixed_meas _ _ _)
    h.ok.x.g11.1 (FH.F8.budget_pos h.c0 h.k1 X).le hq hs
  rw [h.toll_eq] at hh
  exact hh

#print axioms Setup.at_level
end FH.QG.SH.MF
