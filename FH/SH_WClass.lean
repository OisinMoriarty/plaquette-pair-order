/-
  Classify each grid block against any finite family of prescribed rectangular tilts.
-/
import FH.SH_WBoxes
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
variable {ι : Type} {P : Params} {σ : ℝ}

namespace Boxes
variable (t : Boxes ι)

structure Fits (P : Params) (F : Tilt G) : Prop where
  clear : ∀ Q, (∀ i ∈ t.I, Disjoint (region Q) (region (t.R i))) → Flat P F Q t.b
  inner : ∀ i ∈ t.I, ∀ Q, region Q ⊆ region (t.R i) → Flat P F Q (t.b + t.z i)

def profile (σ : ℝ) (h : t.Fits P F) : Profile P F σ where
  e := t.energy
  d := t.layer σ
  enn := t.energy_nn
  dnn := t.layer_nn σ
  sube := t.energy_sub
  subd := t.layer_sub σ
  test := by
    intro n Q hQ
    by_cases he : ∃ i ∈ t.I, (region Q ∩ region (t.R i)).Nonempty
    swap
    · exact Or.inl ⟨t.b,t.small,h.clear Q (fun i hi => Set.disjoint_left.mpr fun z hz hz' =>
        he ⟨i,hi,z,hz,hz'⟩),t.outside Q⟩
    obtain ⟨i,hi,hh⟩ := he
    by_cases ho : region Q ⊆ region (t.R i)
    · exact Or.inl ⟨_,t.unit i hi,h.inner i hi Q ho,t.inside hi ho⟩
    · have hs := inVol_eq (skin_cover hQ hh ho)
      refine Or.inr (mul_le_mul_of_nonneg_left ?_ (scale_nn _ _))
      exact hs.symm.trans_le (Finset.single_le_sum (f:=fun j => inVol (skin (t.R j) n) Q)
        (fun _ _ => inVol_nn _ _) hi)

theorem area_mono (hw : (mesh n:ℝ) ≤ w) : t.area (mesh n) ≤ t.area w := by
  unfold area
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ _
  · have := (t.R i).hlen
    unfold wide; positivity
  · unfold wide; linarith

theorem layer_le (σ : ℝ) (n : ℕ) (Q : Box) :
    t.layer σ n Q ≤ (1228800 * t.area (mesh n)) * (mesh n:ℝ)^σ := by
  have h := Finset.sum_le_sum (s:=t.I) (fun i _ => skin_vol Q (t.R i) n)
  rw [← Finset.mul_sum] at h
  refine (mul_le_mul_of_nonneg_left h (scale_nn σ n)).trans_eq ?_
  have p := zero_lt_one.trans_le (mesh_one n)
  unfold scale area
  field_simp

end Boxes

#print axioms Boxes.profile
#print axioms Boxes.layer_le
end FH.QG.SH.MF
