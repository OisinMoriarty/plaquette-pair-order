/-
  Rectangular volume control implies the bounds for the averaged side and end prisms.
-/
import FH.SH_TTransfer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

def Rect (μ : Mean) (S : Finset Pos) (e f : Sheet) (n : ℕ) (r α C : ℝ) : Prop :=
  ∀ d a b : ℕ, d ≤ n → a ≤ r → b ≤ r → (a ≤ 2*n ∨ b ≤ 2*n) →
    Uniform μ S e (roll X d (plate a b f)) α C

structure Scale (μ : Mean) (S : Finset Pos) (e : Sheet) (F : Field) (P : Sheet)
    (n : ℕ) (r α C M : ℝ) : Prop where
  depth : 0 < n
  width : 2*(n:ℝ) ≤ r
  fee : 0 ≤ α
  price : 0 ≤ C
  normal : Rect μ S e F.nx n r α C
  first : Rect μ S e F.ay n r α C
  second : Rect μ S e F.bz n r α C
  source : Uniform μ S e P 0 M

namespace Scale
variable (h : Scale μ S e F P n r α C M)
include h

theorem side_y (hu : n ≤ u) (hu' : u ≤ 2*n) (hv : 0 < v) (a : ℕ) (hb : b ≤ r) :
    Uniform μ S e (sideY n u v a b F.ay) (2*α/n) (2*C/n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.depth
  have hn' : (n:ℝ) ≤ u := by exact_mod_cast hu
  have hr : (u:ℝ) ≤ r := le_trans (by exact_mod_cast hu') h.width
  have ht := Uniform.prefixAvg X h.depth fun i hi => h.first i u b hi.le hr hb (Or.inl hu')
  refine ((((ht.tr (a•Y)).sub ht).mean Z hv).mul (by positivity : 0 ≤ (u:ℝ)⁻¹)).bound ?_ ?_
  · rw [←div_eq_inv_mul,←two_mul];exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) h.fee) hn hn'
  · rw [←div_eq_inv_mul,←two_mul];exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) h.price) hn hn'

theorem side_z (hu : 0 < u) (hv : n ≤ v) (hv' : v ≤ 2*n) (ha : a ≤ r) (b : ℕ) :
    Uniform μ S e (sideZ n u v a b F.bz) (2*α/n) (2*C/n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.depth
  have hn' : (n:ℝ) ≤ v := by exact_mod_cast hv
  have hr : (v:ℝ) ≤ r := le_trans (by exact_mod_cast hv') h.width
  have ht := Uniform.prefixAvg X h.depth fun i hi => h.second i a v hi.le ha hr (Or.inr hv')
  refine ((((ht.tr (b•Z)).sub ht).mean Y hu).mul (by positivity : 0 ≤ (v:ℝ)⁻¹)).bound ?_ ?_
  · rw [←div_eq_inv_mul,←two_mul];exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) h.fee) hn hn'
  · rw [←div_eq_inv_mul,←two_mul];exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) h.price) hn hn'

theorem end_x (hu : 0 < u) (hv : 0 < v) (ha : a ≤ r) (hb : b ≤ r)
    (hw : a ≤ 2*n ∨ b ≤ 2*n) :
    Uniform μ S e (endX n u v a b F.nx) (α/n) (C/n) := by
  have ht := (h.normal n a b le_rfl ha hb hw).mul (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [←div_eq_inv_mul,←div_eq_inv_mul] at ht
  exact (ht.mean Z hv).mean Y hu

end Scale

#print axioms Scale.side_y
#print axioms Scale.end_x
end FH.QG.SH.MF.Tr
