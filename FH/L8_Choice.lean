/-
Extract a single ordered family whose product of child kernels is controlled by the parent. This selection only uses the already integrated inequality and is made after all slots have been integrated.
-/
import FH.L8_Time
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

variable {m : ℕ}
theorem nonempty_sorted (Pal : Palette) (Q : Box) (eq : Fin m ≃ D.K) :
    ∃ t : Fin m → ℝ, ∃ σ : Equiv.Perm (Fin m), StrictMono t ∧ t ∘ σ.symm ∈ slots D Pal Q eq := by
  classical
  by_contra no
  have emp : ∀ σ, permSet (slots D Pal Q eq) σ = ∅ := fun σ => by
    exact Set.eq_empty_of_forall_notMem fun t ht => no ⟨t,σ,ht⟩
  have v := sorted_vol (Sl := slots D Pal Q eq) (MeasurableSet.univ_pi fun i => measurableSet_Icc)
  rw [slots_vol] at v
  simp only [emp, measure_empty, Finset.sum_const_zero] at v
  exact (not_le.2 (ENNReal.ofReal_pos.mpr (pow_pos Pal.hlen m))) v

theorem positive {E : Type} {a b : ℝ} {Sl : Set (Fin m → ℝ)} (hSm : MeasurableSet Sl)
    (hV : 0 < volume Sl) (e : Fin m → E) (hin : ∀ t ∈ Sl, ∀ i, a < t i ∧ t i < b)
    {F : (Fin m → E) → (Fin m → ℝ) → ℝ≥0∞} (meas : ∀ ev, Measurable (F ev))
    (hpos : ∀ t : Fin m → ℝ, ∀ σ : Equiv.Perm (Fin m), StrictMono t → t ∘ σ.symm ∈ Sl →
        0 < F (e ∘ σ) t) : 0 < ∑' ev, ∫⁻ t in Sx a b m, F ev t := by
  classical
  have ex : ∃ σ : Equiv.Perm (Fin m), 0 < volume (permSet Sl σ) := by
    by_contra no
    have all : ∀ σ, volume (permSet Sl σ) = 0 := fun σ =>
      le_antisymm (not_lt.mp (fun h => no ⟨σ,h⟩)) (zero_le _)
    have v := sorted_vol hSm
    simp only [all, Finset.sum_const_zero] at v
    exact (not_le.2 hV) v
  obtain ⟨σ, hσ⟩ := ex
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (e ∘ σ))
  rw [lintegral_pos_iff_support (meas _), Measure.restrict_apply' (Sx_meas a b m)]
  refine lt_of_lt_of_le hσ (measure_mono fun t ht => ?_)
  obtain ⟨st, hs⟩ := ht
  exact ⟨(hpos t σ st hs).ne', st, fun i => by simpa using hin _ hs (σ i)⟩

/-- The loss d can be arbitrarily small. No measurable selection is used. -/
theorem sample {α : Type*} {good : α → Prop} {Y : α → V8 → ℝ≥0∞} {Z : ℝ≥0∞} {C d : ℝ}
    (h : ∃ p, good p)
    (nonzero : (∀ p, good p → ∃ x : V8 → ℝ, ∀ i, lower (x i) (Y p i)) → 0 < Z)
    (hd : 0 < d)
    (glue : ∀ X : ℝ, (∀ p, good p → ∃ x : V8 → ℝ, X ≤ ∑ i, x i ∧ ∀ i, lower (x i) (Y p i)) →
        lower (X - C) Z) :
    ∃ p, good p ∧ ∀ x : V8 → ℝ, (∀ i, lower (x i) (Y p i)) →
      lower (∑ i, x i - (C + d)) Z := by
  classical
  by_cases top : logZ Z = ⊤
  · obtain ⟨p,g⟩ := h
    exact ⟨p,g,fun x _ => by unfold lower; rw [top]; exact le_top⟩
  by_contra no
  have bad : ∀ p, good p → ∃ x : V8 → ℝ, (∀ i, lower (x i) (Y p i)) ∧
      ¬ lower (∑ i, x i - (C + d)) Z := by
    intro p gp
    by_contra hc
    exact no ⟨p,gp,fun x hx => Classical.byContradiction fun hn => hc ⟨x,hx,hn⟩⟩
  have pos : 0 < Z := nonzero fun p gp => by
    obtain ⟨x,hx,-⟩ := bad p gp
    exact ⟨x,hx⟩
  have bot : logZ Z ≠ ⊥ := by
    unfold logZ; rw [if_neg pos.ne']; split
    · exact top_ne_bot
    · exact EReal.coe_ne_bot _
  let r := (logZ Z).toReal
  have eq : (r : EReal) = logZ Z := EReal.coe_toReal top bot
  have Hl : lower (r + (C + d) - C) Z := by
    refine glue _ fun p gp => ?_
    obtain ⟨x,hx,hn⟩ := bad p gp
    unfold lower at hn
    rw [← eq, EReal.coe_le_coe_iff] at hn
    exact ⟨x,by linarith,hx⟩
  unfold lower at Hl
  rw [← eq, EReal.coe_le_coe_iff] at Hl
  linarith

end FH.L8
