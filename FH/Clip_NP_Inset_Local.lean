/-
A measurable extension argument for comparing a conditional integral
at an arbitrary history to one at an agreeing retained history. Only
measurability on the restricted model is required of the integrand.
-/
import FH.Inset_Meas
import FH.Clip_NP_General_Prior
import FH.Clip_BareRep
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.RiskH.NP.Part FH.RiskH.Part FH.R6.CN Classical
variable {k j : ℕ} {U : Pot M} {F : Fam M g} {L : Label M g}

structure Localizer (M : PM) (g : ℝ) (S : Set M.Hist)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop) : Prop where
  ms : MeasurableSet S
  equiv : ∀ X, Equivalence (agree X)
  localize : ∀ X, ∃ (Y : Set M.Hist) (f : M.Hist → M.Hist),
    MeasurableSet Y ∧ Measurable f ∧ S ⊆ Y ∧
    (∀ w ∈ Y, f w ∈ S ∧ agree X w (f w)) ∧
    (∀ w u, agree X w u → w ∈ Y → u ∈ Y) ∧
    ∀ Q G w G', w ∈ Y → ∀ᵐ z ∂M.ker g Q G (M.ext Q w G'), z ∈ Y

theorem local_int (h : Localizer M g S agree) (a : Lx6 M g agree) {X : Finset M.Cell}
    {Q : M.Cb} {G : ML M} (hX : M.cells Q ⊆ X)
    (hG : ∀ z ∈ G, 0 < M.depth Q (M.mcell z)) {ω ν : M.Hist} (G' : ML M) (hn : ν ∈ S)
    (hx : agree X ω ν) {f : M.Hist → ℂ} (m : Measurable fun z : S => f z.1)
    (r : ∀ w u, u ∈ S → agree X w u → f w = f u) :
    ∫ w, f w ∂M.ker g Q G (M.ext Q ω G') = ∫ w, f w ∂M.ker g Q G (M.ext Q ν G') := by
  obtain ⟨Y,p,my,mp,sub,rep,transfer,hold⟩ := h.localize X
  let f' := Function.extend (Subtype.val : S → M.Hist) (fun z => f z.1) 0
  let F := Y.indicator (f' ∘ p)
  have mf : Measurable F :=
    (((MeasurableEmbedding.subtype_coe h.ms).measurable_extend m measurable_const).comp mp).indicator my
  have eq : ∀ w ∈ Y, F w = f w := by
    intro w hw
    obtain ⟨hp,he⟩ := rep w hw
    unfold F
    rw [Set.indicator_of_mem hw,Function.comp_apply,r w _ hp he]
    exact Subtype.val_injective.extend_apply (fun z : S => f z.1) 0 ⟨p w,hp⟩
  have eq' (w) (hw : w ∈ Y) :
      ∫ z, F z ∂M.ker g Q G (M.ext Q w G') = ∫ z, f z ∂M.ker g Q G (M.ext Q w G') :=
    integral_congr_ae ((hold _ _ _ _ hw).mono eq)
  have eqc := h.equiv X
  rw [← eq' ν (sub hn),← eq' ω (transfer ν ω (eqc.symm hx) (sub hn))]
  refine a.kloc Q X G (ω,G') (ν,G') hX hG ⟨hx,rfl⟩ F mf ?_
  intro w u t
  by_cases hw : w ∈ Y
  · have hu := transfer w u t hw
    obtain ⟨h1,h2⟩ := rep u hu
    rw [eq w hw,eq u hu,r w _ h1 (eqc.trans t h2),r u _ h1 h2]
  · have hu : u ∉ Y := mt (transfer u w (eqc.symm t)) hw
    exact (Set.indicator_of_notMem hw _).trans (Set.indicator_of_notMem hu _).symm

end FH.RiskH.NP.Inset

namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.RiskH.NP.General FH.RiskH.General FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem localizer (P : Params) (g : ℝ) (hor weak : Bool) :
    Localizer (pmC d J P hor) g (chosen g d J) (sees weak) := by
  have m := (cover g d J P hor).ms
  have transfer (X : Finset (RC d J)) (ω ν : HB d J) (a : sees weak X ω ν) :
      Weak.ag X ω ν := by
    cases weak
    · exact Inset.weak a
    · exact a
  refine ⟨m,fun X => ⟨?_,fun z => sym z,?_⟩,fun X => ?_⟩
  · cases weak
    · exact fun _ => ⟨fun _ _ _ _ _ => ⟨rfl,fun _ _ => Iff.rfl⟩,fun _ _ => rfl⟩
    · exact fun _ => ⟨fun _ _ _ _ _ => ⟨rfl,fun _ _ _ => Iff.rfl⟩,fun _ _ => rfl⟩
  · intro ω ν u h k
    cases weak
    · change agB X ω ν at h
      change agB X ν u at k
      exact ⟨fun x t lo hi hx => ⟨(h.1 x t lo hi hx).1.trans (k.1 x t lo hi hx).1,
        fun a ha => ((h.1 x t lo hi hx).2 a ha).trans ((k.1 x t lo hi hx).2 a ha)⟩,
        fun x hx => (h.2 x hx).trans (k.2 x hx)⟩
    · change Weak.ag X ω ν at h
      change Weak.ag X ν u at k
      exact ⟨fun x t lo hi hx => ⟨(h.1 x t lo hi hx).1.trans (k.1 x t lo hi hx).1,
        fun a f ha => ((h.1 x t lo hi hx).2 a f ha).trans ((k.1 x t lo hi hx).2 a f ha)⟩,
        fun x hx => (h.2 x hx).trans (k.2 x hx)⟩
  · refine ⟨{w : HB d J | FineOn g X w.1},rep X,measurable_subtype_coe (FineOn.ms g X),rep_m X,
      fun _ hw => Fine.on hw X,fun w hw => ⟨fine_rep hw,?_⟩,?_,?_⟩
    · cases weak
      · exact agree X w
      · exact Inset.weak (agree X w)
    · exact fun w u huw hw => FineOn.weak hw (transfer X w u huw)
    · intro Q G w G' hw
      exact fineOn_ker P g Q.1 G (FineOn.ext hw Q.1 G')

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.local_int
#print axioms FH.RiskH.NP.Inset.localizer
