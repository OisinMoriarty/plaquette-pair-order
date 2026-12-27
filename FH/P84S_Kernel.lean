/-
The kernels of paired cubes, tested against arbitrary functions. This
completes Motion.Cubes for the actual path model at zero field.
-/
import FH.P84S_Weight
import FH.CT_GlueEmb
open FH.PA FH.PB FH.R6 MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace FH.P84S
variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {p p' : Input n} {S : Finset (RC n n)} {G G' : Finset (MkB n n)}

namespace Motion
def clockEquiv (m : Motion) (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun := m.turnClock
  invFun := m.turnClock
  left_inv := turnClock_twice
  right_inv := turnClock_twice
  measurable_toFun := measurable_pi_lambda _ fun i =>
    m.t.preserving.measurable.comp (measurable_pi_apply (m.turnFin k i))
  measurable_invFun := measurable_pi_lambda _ fun i =>
    m.t.preserving.measurable.comp (measurable_pi_apply (m.turnFin k i))

theorem clock_volume (m : Motion) (k : ℕ) :
    MeasurePreserving (m.turnClock (k:=k)) volume volume := by
  have a : MeasurePreserving (fun (t : Fin k → ℝ) i => m.t.real (t i)) volume volume :=
    volume_preserving_pi fun _ => m.t.preserving
  have b := volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) (m.turnEquiv k)
  have e : m.turnClock (k:=k) = (fun (t : Fin k → ℝ) i => m.t.real (t i)) ∘
      MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) (m.turnEquiv k) := by
    funext t i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin k => ℝ)
      (m.turnEquiv k) t (m.turnFin k i)
    have q : m.turnEquiv k (m.turnFin k i) = i := turnFin_twice k i
    rw [q] at this
    exact congrArg m.t.real this.symm
  rw [e]
  exact a.comp b

namespace CR
variable (c : m.CR n Q Q')
include c

def times (k : ℕ) : Ti Q n k ≃ᵐ Ti Q' n k where
  toFun t := ⟨m.turnClock t.1,c.clocks t.2⟩
  invFun t := ⟨m.turnClock t.1,c.symm.clocks t.2⟩
  left_inv _ := Subtype.ext (turnClock_twice _)
  right_inv _ := Subtype.ext (turnClock_twice _)
  measurable_toFun := ((m.clockEquiv k).measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((m.clockEquiv k).measurable.comp measurable_subtype_coe).subtype_mk

theorem times_volume (k : ℕ) :
    ((volume : Measure (Fin k → ℝ)).comap (Subtype.val : Ti Q n k → _)).map (c.times k) =
      (volume : Measure (Fin k → ℝ)).comap (Subtype.val : Ti Q' n k → _) := by
  have e (R : Box) := MeasurableEmbedding.subtype_coe (Ti_meas (J:=n) R k)
  ext s hs
  rw [Measure.map_apply (c.times k).measurable hs,(e Q).comap_apply,(e Q').comap_apply]
  have q : (Subtype.val '' ((c.times k) ⁻¹' s) : Set (Fin k → ℝ)) =
      m.turnClock ⁻¹' (Subtype.val '' s) := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,hu,rfl⟩
    · rintro ⟨u,hu,hu'⟩
      refine ⟨(c.times k).symm u,?_,?_⟩
      · simpa using hu
      · change m.turnClock u.1 = t
        rw [hu',turnClock_twice]
  rw [q]
  exact (m.clock_volume k).measure_preimage_emb (m.clockEquiv k).measurableEmbedding _
end CR

namespace Gluing
variable (h : m.Gluing Q Q' S p p' G G') (P : Params)
include h

theorem path_iff {l : Lin Q n n} {t : Fin l.1.1 → ℝ} (ht : t ∈ Ti Q n l.1.1) :
    (Can n (h.host l t) ∧ KinOf Q p (h.host l t)) ↔
      Can n (h.image l t) ∧ KinOf Q' p' (h.image l t) := by
  refine ⟨fun q => ⟨h.can ht q.1,h.kin ht q.1 q.2⟩,fun q => ?_⟩
  have e : h.symm.image (h.c.label l) (m.turnClock t) = h.host l t := by
    have : ∀ (l' : Lin Q n n) (s : Fin l'.1.1 → ℝ) (e : l' = l) (he : HEq s t),
        glu Q G (ext Q p) l' s = glu Q G (ext Q p) l t := by
      rintro _ _ rfl he; rw [eq_of_heq he]
    exact this _ _ (h.c.label_twice l) (heq_of_eq (turnClock_twice (m:=m) t))
  have a := h.symm.can (h.c.clocks ht) q.1
  have b := h.symm.kin (h.c.clocks ht) q.1 q.2
  rw [e] at a b
  exact ⟨a,b⟩

theorem density {l : Lin Q n n} (t : Ti Q n l.1.1) :
    Kf P 0 Q' 1 (ext Q' p') (h.image l t.1) = Kf P 0 Q 1 (ext Q p) (h.host l t.1) := by
  unfold Kf
  by_cases q : Can n (h.host l t.1) ∧ KinOf Q p (h.host l t.1)
  · rw [if_pos q,if_pos ((h.path_iff t.2).mp q),h.weight P 0 t.2 q.1 q.2]; rfl
  · rw [if_neg q,if_neg fun q' => q ((h.path_iff t.2).mpr q')]

theorem den_map (l : Lin Q n n) :
    (CT.Arb.den P 0 Q G (ext Q p) l).map (h.c.times l.1.1) =
      CT.Arb.den P 0 Q' G' (ext Q' p') (h.c.label l) := by
  unfold CT.Arb.den
  refine Eq.trans ?_ (congrArg (fun μ => Measure.withDensity μ _) (h.c.times_volume l.1.1))
  ext s hs
  have E := (h.c.times l.1.1).measurableEmbedding
  rw [Measure.map_apply E.measurable hs,withDensity_apply _ (E.measurable hs),
    withDensity_apply _ hs,E.restrict_map,E.lintegral_map]
  exact lintegral_congr fun t => (h.density P t).symm

theorem images : (kerC P 0 Q' G' (ext Q' p')).map Subtype.val =
    Measure.sum fun l => (CT.Arb.den P 0 Q G (ext Q p) l).map fun t => h.image l t.1 := by
  rw [CT.Arb.ker_sum P 0 (Rok_ext Q' p'.1 p'.2)]
  ext s hs
  rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs,← h.c.labels.tsum_eq]
  refine tsum_congr fun l => ?_
  change ((CT.Arb.den P 0 Q' G' (ext Q' p') (h.c.label l)).map _) s = _
  rw [← h.den_map P l,Measure.map_map (CT.Arb.emb _ _ _ _).measurable
    (h.c.times l.1.1).measurable]
  rfl

theorem integral {f f' : HB n n → ℂ}
    (hf : ∀ ω ω', m.HR S (ω,G) (ω',G') → f ω = f' ω') :
    ∫ ω, f ω ∂kerC P 0 Q G (ext Q p) = ∫ ω, f' ω ∂kerC P 0 Q' G' (ext Q' p') := by
  let F := fun g : HB n n → ℂ => Function.extend Subtype.val g 0
  have ef : ∀ g ω, F g ω.1 = g ω := fun g ω => Subtype.val_injective.extend_apply g 0 ω
  have er : ∀ (μ : Measure (HB n n)) g, ∫ ω, g ω ∂μ = ∫ ω, F g ω ∂μ.map Subtype.val := by
    intro μ g
    rw [FH.PD.val_emb.integral_map]
    simp only [ef]
  rw [er _ f,er _ f',h.images P,CT.Arb.ker_sum P 0 (Rok_ext Q p.1 p.2)]
  refine CT.Arb.eq (fun l => CT.Arb.emb _ _ _ _) (fun l => ?_) fun l => ?_
  · exact (CT.Arb.emb Q' G' (ext Q' p') (h.c.label l)).comp
      (h.c.times l.1.1).measurableEmbedding
  · unfold CT.Arb.den
    rw [ae_withDensity_iff (CT.Arb.kf_meas P 0 l)]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have q : Can n (h.host l t.1) ∧ KinOf Q p (h.host l t.1) := by
      by_contra q
      exact ht (if_neg q)
    exact (ef f ⟨_,q.1⟩).trans ((hf _ _ (h.related t.2 q.1 q.2)).trans
      (ef f' ⟨_,h.can t.2 q.1⟩).symm)
end Gluing

/-- All cube data of the comparison, for every motion. -/
theorem cubes (m : Motion) (n : ℕ) [NeZero n] (P : Params) : m.Cubes n P where
  walls _ _ _ _ c h := c.admission h
  paths _ _ _ _ _ _ _ c hs _ k g hd _ _ hf := (Gluing.mk c hs k g hd).integral P hf
end Motion

/-- Only the primitive family is left in the symmetry field. -/
theorem Dir.bridge_primitive {P : Params} {ρ₀ ρ : ℝ} {X : Finset Cell}
    (r : Dir) (s : Scale n X ρ₀ ρ) (h : 3000 ≤ ρ₀) (F₀ : FH.C.Fam (pmC n n P true) 0)
    (init : ∃ rel, Attached.FR (Motion.comparison ((r.centred n n X).cubes n P)
      (r.centred_lawful n n X) h s.high) F₀ F₀ rel) : Attached.Bridge r n X ρ₀ ρ F₀ :=
  r.bridge s h _ F₀ init

end FH.P84S
#print axioms FH.P84S.Motion.Gluing.integral
#print axioms FH.P84S.Motion.cubes
#print axioms FH.P84S.Dir.bridge_primitive
