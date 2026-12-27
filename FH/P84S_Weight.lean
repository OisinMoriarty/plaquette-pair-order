/-
The interior weight is unchanged by a motion of the glued history:
amplitudes match event by event and the occupation integral is
reflected in the clock.
-/
import FH.P84S_Glued
open FH.PA FH.PB FH.R6 MeasureTheory Classical
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.P84S
variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {p p' : Input n} {S : Finset (RC n n)} {G G' : Finset (MkB n n)}
    {l : Lin Q n n} {t : Fin l.1.1 → ℝ}

theorem Sign.preserving (σ : Sign) : MeasurePreserving σ.real (volume : Measure ℝ) volume := by
  cases σ with
  | keep => exact MeasurePreserving.id _
  | turn c => exact Measure.measurePreserving_sub_left volume (c:ℝ)

def amps (P : Params) (g : ℝ) (Q : Box) (n : ℕ) [NeZero n] (ω : Hs n) : ℝ :=
  ∏ i, if inA Q n (ω.2 i,ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1

theorem amps_glued (P : Params) (g : ℝ) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (ht : t ∈ Ti Q n l.1.1) :
    amps P g Q n (glu Q G (ext Q p) l t) = ((Il G l t).map fun a => am P g a.2).prod := by
  let f := fun a : ℝ × Ac n => if inA Q n a then am P g a.2 else 1
  have e : ∀ ω : Hs n, amps P g Q n ω = ((acs ω).map f).prod := by
    intro ω
    unfold acs amps
    rw [List.map_ofFn,List.prod_ofFn]; rfl
  rw [e,((acs_glu Q G (ext Q p) l t).map f).prod_eq,List.append_assoc,List.map_append,
    List.prod_append]
  have h₁ : ((acs (ext Q p).2.2.1).map f).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact if_neg ((Rok_ext Q p.1 p.2).out a ha)
  rw [h₁,one_mul]
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  exact if_pos (Il_in hG l ht.2 ha)

theorem occ_inside (i : Interior n Q) (ω : Hs n) :
    ocR n ω (fun x s => inS Q x ∧ inT Q n s) =
      ∑ x, if inS Q x then ∫ s in Set.Ioo Q.t0 Q.t1, ((vl ω x s).n : ℝ) else 0 := by
  unfold ocR
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  by_cases hx : inS Q x
  · rw [if_pos hx,← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Ioc (0:ℝ) n
    · simp only [Set.indicator_of_mem hs,hx,true_and,i.clock hs.1.le hs.2]
      by_cases q : s ∈ Set.Ioo Q.t0 Q.t1 <;> simp only [q,if_true,if_false,Set.indicator_of_mem,
        Set.indicator_of_notMem,not_false_iff]
    · have hs' : s ∉ Set.Ioo Q.t0 Q.t1 := fun q => hs
        ⟨i.t.1.trans q.1,(q.2.trans i.t.2).le⟩
      simp only [Set.indicator_of_notMem hs,Set.indicator_of_notMem hs']
  · simp [hx]

namespace Motion.Gluing
variable (h : m.Gluing Q Q' S p p' G G')
include h

theorem amplitude (P : Params) (g : ℝ) (ht : t ∈ Ti Q n l.1.1) :
    amps P g Q' n (h.image l t) = amps P g Q n (h.host l t) := by
  rw [amps_glued P g h.d ht]
  refine (amps_glued P g h.symm.d (h.c.clocks ht)).trans ?_
  rw [((h.c.inner_perm l t h.g).map _).prod_eq,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => m.ac_am P g a.2)

theorem occupation (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) :
    ocR n (h.image l t) (fun x s => inS Q' x ∧ inT Q' n s) =
      ocR n (h.host l t) (fun x s => inS Q x ∧ inT Q n s) := by
  rw [occ_inside h.c.interior,occ_inside h.c.interior']
  let e : Equiv.Perm (Pl n) := ⟨m.pl,m.pl,m.pl_pl,m.pl_pl⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if inS Q' (m.pl x) then _ else _) = _
  by_cases hx : inS Q x
  · rw [if_pos hx,if_pos ((h.c.base x).mpr hx)]
    have em : MeasurableEmbedding m.t.real :=
      (MeasurableEquiv.mk ⟨m.t.real,m.t.real,m.t.real_real,m.t.real_real⟩
        m.t.preserving.measurable m.t.preserving.measurable).measurableEmbedding
    have pre : m.t.real ⁻¹' Set.Ioo Q'.t0 Q'.t1 = Set.Ioo Q.t0 Q.t1 :=
      Set.ext fun s => h.c.slots s
    change ∫ s in Set.Ioo Q'.t0 Q'.t1, ((vl (h.image l t) (m.pl x) s).n:ℝ) = _
    rw [← m.t.preserving.setIntegral_preimage_emb em
      (fun s => ((vl (h.image l t) (m.pl x) s).n:ℝ)) (Set.Ioo Q'.t0 Q'.t1),pre]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have fin : ∀ᵐ s : ℝ, s ∉ {s | s ∈ (acs (h.host l t)).map Prod.fst} :=
      (List.finite_toSet _).measure_zero _ |> measure_eq_zero_iff_ae_notMem.mp
    filter_upwards [fin] with s hs hm
    rw [h.word ht hc hK hx hm hs]
  · rw [if_neg hx,if_neg fun q => hx ((h.c.base x).mp q)]

theorem weight (P : Params) (g : ℝ) (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) :
    Din P g Q' n (h.image l t) = Din P g Q n (h.host l t) := by
  have a := h.amplitude P g ht
  have b := h.occupation ht hc hK
  unfold amps at a
  unfold Din
  rw [b]
  exact congrArg (fun z => er (z * _)) a
end Motion.Gluing
end FH.P84S
#print axioms FH.P84S.Motion.Gluing.weight
