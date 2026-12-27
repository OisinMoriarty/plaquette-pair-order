/-
  For a finite price at least D^(γ/p₁), all relevant sides are unscreened and their amplitudes coincide.
-/
import FH.SH_ICheap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

structure High (P : Params) (s : ℝ) (H : ℝ≥0∞) : Prop where
  fin : H ≠ ⊤
  test : ∀ u, 0 < u → u ≤ s → ¬ Screened P H u
  scale : ∀ u, 0 < u → u ≤ s → TT P H u = (u^(-P.γ))^2*u^3

theorem high (hx : X.Ok) (hs : SameP X.X.P₀ P) (hd : 1 < s) (hf : H ≠ ⊤)
    (hh : er (s^(P.γ / P.p₁)) ≤ H) : High P s H := by
  have hp : 0 < P.p₁ := by rw [hs.2.2.2.2.2.1]; exact hx.x.g12.1
  have hγ : 0 < P.γ := by rw [hs.2.1];exact hx.gpos
  have hξ : 0 < P.ξ₁ := by rw [same_ξ hs]; exact (FHGR.exps hx).2.2.1
  have hξ' : P.ξ₁ < P.γ/P.p₁ := by
    unfold Params.ξ₁
    apply div_lt_div_of_pos_right _ hp
    rw [hs.2.2.2.2.1,hs.2.1]
    exact hx.x.g12.2.2
  have hs' : 0 < s := by linarith
  refine ⟨hf,?_,?_⟩
  · intro u hu hul
    unfold Screened
    exact not_le.mpr (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
      (Real.rpow_pos_of_pos hs' _)).mpr
      ((Real.rpow_le_rpow hu.le hul hξ.le).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hd hξ'))) hh)
  · intro u hu hul
    have ht : s^(P.γ/P.p₁) ≤ H.toReal := (ENNReal.ofReal_le_iff_le_toReal hf).mp hh
    have hm := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs' _) ht
      (neg_nonpos.mpr hp.le)
    rw [← Real.rpow_mul hs'.le,show P.γ/P.p₁*(-P.p₁) = -P.γ by field_simp] at hm
    have h₁ := hm.trans (Real.rpow_le_rpow_of_nonpos hu hul (neg_nonpos.mpr hγ.le))
    rw [TT,amp,← ENNReal.toReal_rpow,max_eq_left ((min_le_right _ _).trans h₁)]

theorem High.same {T : Box} (h : High P s H) (h' : High P s H') (lam : Record)
    (hl : 0 < T.s) (hu : T.s ≤ s) : Admitted P H T lam = Admitted P H' T lam := by
  simp only [Admitted,Passes,test1,test4,test5,test6,test7,h.fin,h'.fin,
    h.test _ hl hu,h'.test _ hl hu,h.scale _ hl hu,h'.scale _ hl hu]

#print axioms high
#print axioms High.same
end FH.QG.SH.Gauge
