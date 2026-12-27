/-
  The two terminal rim corrections and the total contribution from interior sources.
-/
import FH.SH_TBoxes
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

namespace Scale
variable (h : Scale μ S e F P n r α C M)
include h

theorem rim_y (hb : b ≤ r) : Uniform μ S e (rimY n b F.nx) (α/n) (C/n) := by
  have ht := Uniform.avg (f:=fun i => roll X n (plate i b F.nx)) h.depth
    (fun i hi => h.normal n i b le_rfl (le_trans (by exact_mod_cast (show i ≤ 2*n by omega)) h.width)
      hb (Or.inl (by omega)))
  have hh := (ht.mean Z h.depth).mul (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [←div_eq_inv_mul,←div_eq_inv_mul] at hh
  have he : rimY n b F.nx =
      (n:ℝ)⁻¹ • mix Z n ((n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, roll X n (plate i b F.nx)) := by
    rw [rimY,←mix_drift,mix_comm X Z,mix_eval X,drift_eval]
    simp only [plate,map_smul,map_sum]
  rw [he];exact hh

theorem rim_z (ha : a ≤ r) : Uniform μ S e (rimZ n a F.nx) (α/n) (C/n) := by
  have ht := Uniform.avg (f:=fun i => roll X n (plate a i F.nx)) h.depth
    (fun i hi => h.normal n a i le_rfl ha (le_trans (by exact_mod_cast (show i ≤ 2*n by omega)) h.width)
      (Or.inr (by omega)))
  have hh := ht.mul (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [←div_eq_inv_mul,←div_eq_inv_mul] at hh
  rw [rimZ,mix_eval,drift_eval,map_smul,map_sum]
  simp only [roll_comm Z Y]
  exact hh

theorem marks (hu : 0 < u) (hv : 0 < v) (ha : a ≤ r) (hb : b ≤ r) :
    Uniform μ S e (pins n u v a b P) 0 (n*r^2*M) := by
  have ht := (h.source.total Z b).total Y a
  simp only [mul_zero] at ht
  have hh := ((ht.prefixBound (le_refl 0) X h.depth).mean Z hv).mean Y hu
  rw [mul_zero] at hh
  refine hh.bound le_rfl ?_
  have hm := h.source.bill.price
  have hr := (Nat.cast_nonneg a).trans ha
  calc
    _ = n * (a*b:ℝ) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by rw [sq];exact mul_le_mul ha hb (by positivity) hr) (by positivity)) hm

end Scale

#print axioms Scale.rim_y
#print axioms Scale.rim_z
#print axioms Scale.marks
end FH.QG.SH.MF.Tr
