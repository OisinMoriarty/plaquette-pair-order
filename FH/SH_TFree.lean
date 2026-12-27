/-
  The translated discrete face estimate for a field without interior sources. All orientations and all integer tangential lengths are allowed.
-/
import FH.SH_TBroad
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

structure Inputs (μ : Mean) (S : Finset Pos) (F : Field) (r A B σ : ℝ) : Prop where
  pos : 0 < σ
  upper : σ ≤ 1
  nnA : 0 ≤ A
  nnB : 0 ≤ B
  normal : Small μ S F.nx r A B σ
  first : Small μ S F.ay r A B σ
  second : Small μ S F.bz r A B σ

def fraction (C : ℝ) := 1/(288 + 32*C)
def multiplier (C : ℝ) := 1 + 8/fraction C

theorem fraction_good (hc : 0 ≤ C) :
    0 < fraction C ∧ fraction C ≤ 1/288 ∧ 32*C*fraction C ≤ 1 := by
  unfold fraction
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
  linarith

theorem Inputs.data (h : Inputs μ S F r A B σ) (hc : 0 ≤ C) :
    Data μ S F r (fraction C) (multiplier C*A) (multiplier C*B) σ := by
  obtain ⟨hp,hh,_⟩ := fraction_good hc
  have h₀ : 0 ≤ multiplier C := by unfold multiplier;positivity
  exact ⟨h.pos,mul_nonneg h₀ h.nnA,mul_nonneg h₀ h.nnB,hp,hh,
    h.normal.linear hp,h.first.linear hp,h.second.linear hp⟩

namespace Patch
variable (H : Patch)

theorem free_data (h : Data μ S F H.r δ A B σ) (hs : σ ≤ 1)
    (hd : H.r ≤ C*(2:ℝ)^H.m) (hc : 32*C*δ ≤ 1)
    (hl : Local μ S F 0 (2^H.m) H.a H.b) :
    Paid μ (H.total F S) ((72*seriesC σ + 16*C)*rate A B σ H.r) := by
  let d : Depth := fun _ _ => H.m
  have hb := H.broad h hs hd hc (H.test_unit F)
  have hm : H.Middle μ S F d (8*C*rate A B σ H.r) := H.middle_of hb.bill
  have he := H.level_data (d:=d) (M:=0) h (H.test_unit F) (by
    intro k hk t _ p
    rw [map_zero,zero_div]
    exact Bill.zero)
  refine (H.trace hl (fun _ _ _ _ => le_rfl) h.pos (by linarith [h.nnA])
    (by linarith [h.nnB]) he hm).cost ?_
  unfold allCost rate
  linarith only [mul_le_mul_of_nonneg_right (series_le h.pos) h.nnA]

def freeC (σ C : ℝ) := (72*seriesC σ + 16*C)*multiplier C

theorem freeC_pos (hs : 0 < σ) (hc : 0 ≤ C) : 0 < freeC σ C := by
  have hh := zero_lt_one.trans_le (series_le hs)
  have h₀ := (fraction_good hc).1
  unfold freeC multiplier
  positivity

theorem free (h : Inputs μ S F H.r A B σ) (hc : 0 ≤ C) (hd : H.r ≤ C*(2:ℝ)^H.m)
    (hl : Local μ S F 0 (2^H.m) H.a H.b) :
    Paid μ (H.total F S) (freeC σ C * (A + B*H.r^(σ-1))) := by
  refine (H.free_data (h.data hc) h.upper hd (fraction_good hc).2.2 hl).cost ?_
  unfold freeC rate
  exact le_of_eq (by ring)

end Patch

#print axioms Patch.free
end FH.QG.SH.MF.Tr
