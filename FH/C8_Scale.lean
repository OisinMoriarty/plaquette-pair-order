/-
The elementary level of a fitted cube equals that of a virtual-grid patch. The outer record and each small cube have the same nominal elementary width.
-/
import FH.C8_Phase
import FH.QF_Big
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
variable {B : ℕ} {s : ℝ}

theorem levels (hp : 0 < B) (h : (B : ℝ) ≤ s/2^k) :
    lastLevel B s = k + lastLevel B (s/2^k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have e : s / 2^(k+1) = (s/2)/2^k := by rw [pow_succ'];field_simp
    rw [e] at h ⊢
    have h0 : 0 ≤ s/2 := by
      have g := (le_div_iff₀ (by positivity)).mp h
      exact (by positivity : 0 ≤ (B:ℝ)*2^k).trans g
    have h2 := h.trans (div_le_self h0 (one_le_pow₀ (by norm_num)))
    rw [last_half hp (by linarith),ih h]; omega

def dep (P : Params) (V : Box) (k : ℕ) := lastLevel P.B (size V k)
def unit (P : Params) (V : Box) (k : ℕ) := size V k / 2 ^ dep P V k

structure Mesh (P : Params) (c : DConst) (Q V : Box) (k : ℕ) : Prop extends Fit c Q V k where
  d1 : D1 P c
  fine : 2 * P.B * (c.k₀ + 1) ≤ size V k

namespace Mesh
variable (g : Mesh P c Q V k)
include g

theorem b8 : (8192:ℝ) ≤ P.B := B8 g.d1

theorem bpos : 0 < P.B := by
  exact_mod_cast (show (0:ℝ)<P.B by linarith [g.b8])

theorem bs : (P.B : ℝ) ≤ size V k := by nlinarith [g.fine,g.toFit.k0,g.b8]

theorem last : lastLevel P.B V.s = k + dep P V k := levels g.bpos g.bs

theorem lastQ : lastLevel P.B Q.s = k + dep P V k := by rw [g.same,g.last]

theorem jq : c.k₀ ≤ 2 ^ dep P V k := by
  have hx : size V k < 2 * P.B * 2 ^ dep P V k := (lvl g.b8 g.bs).2
  have h1 : (0:ℝ) < 2 * P.B := by linarith [g.b8]
  have := (mul_lt_mul_iff_right₀ h1).mp (g.fine.trans_lt hx)
  linarith

theorem unit_bound : (P.B:ℝ) ≤ unit P V k ∧ unit P V k < 2 * P.B := by
  rw [unit,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact lvl g.b8 g.bs

theorem r8 : 8192 ≤ unit P V k := g.b8.trans g.unit_bound.1

theorem root_unit : unit P V k = Q.s / 2 ^ lastLevel P.B Q.s := by
  rw [g.lastQ,g.same,unit,size,pow_add];field_simp

theorem dep_limit : (2:ℝ) ^ lastLevel P.B Q.s ≤ Q.s := by
  have e := (le_div_iff₀ (by positivity)).mp (g.r8.trans_eq g.root_unit)
  linarith [show (0:ℝ) < 2 ^ lastLevel P.B Q.s by positivity]

theorem small_dep : (2:ℝ) ^ dep P V k ≤ Q.s := by
  refine le_trans ?_ g.dep_limit
  rw [g.lastQ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem root : NQ Q c.k₀ (lastLevel P.B Q.s) (unit P V k) := by
  have n := g.near
  refine ⟨n.1,n.2.1.trans (min_le_left _ _),n.2.2.1.trans (min_le_left _ _),
    n.2.2.2.trans (min_le_left _ _),g.jq.trans ?_,g.root_unit,g.r8⟩
  rw [g.lastQ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem small (hu : ∀ i, u i < 2^k) : NQ (cell Q V k u) c.k₀ (dep P V k) (unit P V k) := by
  have n := g.toFit.near_cell (le_trans (by positivity) g.d1.cPb) hu
  exact ⟨n.1,n.2.1.trans (min_le_left _ _),n.2.2.1.trans (min_le_left _ _),
    n.2.2.2.trans (min_le_left _ _),g.jq,rfl,g.r8⟩

end Mesh
end FH.C8
#print axioms FH.C8.Mesh.small
