/-
Canonical spatial transport uses a fresh sort of the transformed actions.
No success hypothesis on the infinite history and no consistency
hypothesis on the torus representative are required.
-/
import FH.P84S_Fill
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S
variable {d J : ℕ} [NeZero d]
    {ω ω' : HB d J} {a : Ac d} {u : Pl d × Letter × Letter}
    {x : Pl d} {t s : ℝ}

lemma act_good (h : (t,a) ∈ acs ω.1) : gd a := by
  obtain ⟨i,hi⟩ := mem_acs'.mp h
  rw [← (Prod.mk.inj hi).2]
  exact ω.2.gd i

lemma act_time (h : (t,a) ∈ acs ω.1) : 0 < t ∧ t < J := by
  obtain ⟨i,hi⟩ := mem_acs'.mp h
  rw [← (Prod.mk.inj hi).1]
  exact ω.2.tm i

lemma act_letter [NeZero J] (hd : 2 ≤ d) (h : (t,a) ∈ acs ω.1) (hu : u ∈ uo a) :
    vl ω.1 u.1 t = u.2.2 := by
  obtain ⟨i,hi⟩ := mem_acs'.mp h
  obtain ⟨ht,ha⟩ := Prod.mk.inj hi
  subst t a
  have hm : At ω.1 u.1 i := at_iff.mpr ⟨u,hu,rfl⟩
  rw [vl_at ω.2 hm]
  exact congrArg (fun w => w.2.2) (uo_single hd (ω.2.gd i) (at_mem hm) hu rfl)

lemma vl_const (hst : s ≤ t) (hf : ∀ i, s < ω.1.2 i → ω.1.2 i ≤ t → ¬At ω.1 x i) :
    vl ω.1 x s = vl ω.1 x t := by
  by_cases he : ∃ i, ω.1.2 i ≤ s ∧ At ω.1 x i
  · obtain ⟨i,hi,ha,hl⟩ := last_ex (· ≤ s) he
    rw [vl_last hi ha hl]
    exact (vl_last (hi.trans hst) ha (fun j hj h => hl j (le_of_not_gt fun g => hf j g hj h) h)).symm
  · push_neg at he
    rw [vl_none he]
    exact (vl_none fun i hi h => he i (le_of_not_gt fun g => hf i g hi h) h).symm

namespace Motion
variable (m : Motion)

theorem spatial [NeZero J] (ω : HB d J) :
    ∃ ω' : HB d J, ω'.1.1.2.1 = (fun x => ω.1.1.2.1 (m.pl x)) ∧
      ∀ t a, (t,a) ∈ acs ω'.1 ↔ (t,m.ac a) ∈ acs ω.1 := by
  apply realize _ (fun t a => (t,m.ac a) ∈ acs ω.1)
  · refine ((List.finite_toSet (acs ω.1)).image (fun p => (p.1,m.ac p.2))).subset ?_
    rintro ⟨t,a⟩ h
    exact ⟨(t,m.ac a),h,Prod.ext rfl (m.ac_ac _)⟩
  · exact fun _ _ h => act_time h
  · intro _ a h
    simpa only [m.ac_ac] using m.ac_gd (act_good h)
  · intro t a b ha hb u hu v hv e
    exact Function.Involutive.injective m.ac_ac (same_act ha hb (m.mem_uo.mpr hu)
      (m.mem_uo.mpr hv) (congrArg m.pl e))

theorem spatial_word [NeZero J] (hd : 2 ≤ d) (ht : m.t = .keep)
    (hi : ω'.1.1.2.1 = (fun x => ω.1.1.2.1 (m.pl x)))
    (he : ∀ t a, (t,a) ∈ acs ω'.1 ↔ (t,m.ac a) ∈ acs ω.1)
    (x : Pl d) (t : ℝ) : vl ω'.1 (m.pl x) t = vl ω.1 x t := by
  have ft : ∀ i, At ω'.1 (m.pl x) i → ∃ j, ω.1.2 j = ω'.1.2 i ∧ At ω.1 x j := by
    intro i hi'
    exact at_exists ((he _ _).mp (mem_acs'.mpr ⟨i,rfl⟩))
      (m.mem_uo.mpr (at_mem hi')) (m.pl_pl _)
  by_cases hs : ∃ i, ω.1.2 i ≤ t ∧ At ω.1 x i
  · obtain ⟨i,h₁,h₂,h₃⟩ := last_ex (· ≤ t) hs
    have hf : ∀ j, ω.1.2 i < ω'.1.2 j → ω'.1.2 j ≤ t → ¬ At ω'.1 (m.pl x) j := by
      intro j h hj hj'
      obtain ⟨k,hk,ha⟩ := ft j hj'
      rw [← hk] at h hj
      exact (not_lt.mpr (h₃ k hj ha)) (can_mono ω.2 h)
    have hm : (ω.1.2 i,m.ac (ω.1.1.2.2 i)) ∈ acs ω'.1 := by
      rw [he,m.ac_ac]; exact mem_acs'.mpr ⟨i,rfl⟩
    rw [← vl_const h₁ hf,vl_last h₁ h₂ h₃]
    simpa only [unit,pair,ht,Sign.rev,Bool.false_eq_true,if_false] using
      act_letter hd hm (m.mem_uo.mpr (at_mem h₂))
  · push_neg at hs
    have hf : ∀ i, ω'.1.2 i ≤ t → ¬ At ω'.1 (m.pl x) i := by
      intro i h ha
      obtain ⟨k,hk,hb⟩ := ft i ha
      exact hs k (by rwa [hk]) hb
    rw [vl_none hf,vl_none hs,hi]
    exact congrArg ω.1.1.2.1 (m.pl_pl _)

end Motion
end FH.P84S
#print axioms FH.P84S.act_letter
#print axioms FH.P84S.vl_const
#print axioms FH.P84S.Motion.spatial
#print axioms FH.P84S.Motion.spatial_word
