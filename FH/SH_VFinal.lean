/-
  D.17, continuum input. The slope bound and margin both precede the requested face accuracy.
-/
import FH.SH_VGrid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


theorem initial {q : V → ℝ} {c C C₁ : ℝ} {l : FluxSys_D}
    (h : FHE.E1 q c C) (hC : FH.Cmin q l < ENNReal.ofReal C₁) :
    ∃ J : V → V, L2v Q J ∧ IsNormal J l ∧ (∫ x in Q, FHE.conj q (J x)) < C₁ := by
  unfold FH.Cmin at hC
  obtain ⟨J,hJ⟩ := iInf_lt_iff.1 hC
  obtain ⟨⟨hj,hn⟩,hc⟩ := iInf_lt_iff.1 hJ
  have hj' := (L2_eq _).1 hj
  rw [costI_eq,(conj_int h hj').2] at hc
  exact ⟨J,hj',hn,lt_of_not_ge fun hh => hc.not_ge (ENNReal.ofReal_le_ofReal hh)⟩

theorem _root_.FH.QG.SH.field17 : FH.Field17 := by
  intro q hq l hl ht C₁ hC Λ hΛ
  obtain ⟨hv,c,C,hc,hb⟩ := hq
  have h : FHE.E1 q c C := ⟨hc,hv,fun z => (hb z).1,fun z => (hb z).2⟩
  obtain ⟨J,hj,hn,hcost⟩ := initial h hC
  let T := ∫ x in Q, FHE.conj q (J x)
  let ρ := (C₁-T)/2
  have hρ : 0 < ρ := div_pos (sub_pos.2 hcost) (by norm_num)
  obtain ⟨M,hm,hs,hp⟩ := prepare h hj hn (show 0 ≤ 8*Λ by positivity) hρ
  refine ⟨M,hm,ρ/4,by positivity,fun ε hε => ?_⟩
  obtain ⟨N,u,hu⟩ := resolve h hl ht hΛ hε hρ hs (hp _ (rate_nn hΛ))
  refine ⟨N,fun i => (u i).z,fun i => (u i).v,fun i => ⟨(u i).grad,(u i).cap⟩,fun j => ?_⟩
  obtain ⟨n,hj',hh⟩ := ((eventually_ge_atTop j).and hu).exists
  have eq : T + ρ + ρ = C₁ := by unfold ρ; ring
  change Grid l q Λ ε (ρ / 4) (T + ρ + ρ) _ n at hh
  rw [eq] at hh
  exact ⟨n,hj',hh⟩

#print axioms initial
#print axioms FH.QG.SH.field17
end FH.QG.SH.VF
