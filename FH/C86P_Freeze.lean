/-
H.8(b) at two fixed times. Hold every primitive at s on [0,1) and at t at 1.
The microscopic identities pass to the held primitives, and all coordinates
of a held first variation are read by the labelled jets with two samples.
So the integrability of these jets gives every input of the trial formula.
The exceptional sets may depend on s and t: the output of the recursion is a
deterministic integral at a fixed history.
-/
import FH.C86P_Integrals
import FH.C86F_Fibre
import FH.C86Z_Moments

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P
open Classical

def hold (s t u : ℝ) : ℝ := if u < 1 then s else t

def readAt {V E : Type*} (σ : ℝ → ℝ) (K : Kernels V E) : Kernels V E :=
  (fun x u => K.1 x (σ u), fun e u => K.2 e (σ u))

section hold
variable {s t : ℝ}

theorem hold_zero : hold s t 0 = s := if_pos zero_lt_one
theorem hold_one : hold s t 1 = t := if_neg (lt_irrefl _)

theorem hold_mem (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (u : ℝ) : 0 ≤ hold s t u ∧ hold s t u ≤ 1 := by
  unfold hold
  split
  · exact ⟨hs,hst.trans ht⟩
  · exact ⟨hs.trans hst,ht⟩

theorem hold_mono (hst : s ≤ t) {u v : ℝ} (h : u ≤ v) : hold s t u ≤ hold s t v := by
  unfold hold
  split_ifs with a b b
  · exact le_rfl
  · exact hst
  · exact absurd (h.trans_lt b) a
  · exact le_rfl

end hold

variable {V E : Type} [Fintype V] [Fintype E] {src dst : E → V}

theorem defect_readAt (σ : ℝ → ℝ) (K : Kernels V E) (g : V → ℝ) (u v : ℝ) :
    defect src dst (readAt σ K) g u v = defect src dst K g (σ u) (σ v) := rfl

open FH.W13 FH.C86Z FH.C86F

/-- Coordinatewise integrability is read from the jet. The null set of the
comparison may depend on the coordinate and on the time. -/
theorem First.integrable_of_fits {V E : Type} {α Ω : Type} [Nonempty (V ⊕ E)] [Fintype α]
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Jet α} {A : Ω → First V E}
    (pk : ℝ → V ⊕ E → Pick α V E) (hc : ∀ u c, (pk u c).channel = c) (hu : ∀ u c, (pk u c).t = u)
    (hf : ∀ u c, ∀ᵐ w ∂μ, Fits (pk u c) (F w) (A w)) (hJ : IntJ μ F) : First.IntegrableAt μ A := by
  constructor
  · refine (hJ Slot.vacant).re.congr ?_
    filter_upwards [hf 0 (Classical.arbitrary _)] with w hw
    exact congrArg Complex.re hw.base
  · intro x u _ _
    refine (hJ (Function.update Slot.vacant (pk u (.inl x)).i (some (pk u (.inl x)).a))).re.congr ?_
    filter_upwards [hf u (.inl x)] with w hw
    have h := congrArg Complex.re hw.leg
    simpa [Pick.value, hc, hu, singletonCF] using h
  · intro e u _ _
    refine (hJ (Function.update Slot.vacant (pk u (.inr e)).i (some (pk u (.inr e)).a))).im.congr ?_
    filter_upwards [hf u (.inr e)] with w hw
    have h := congrArg Complex.im hw.leg
    simpa [Pick.value, hc, hu, singletonCF] using h

namespace Cube
variable {M : PM} {α : Type} [Fintype α] {V E : Type} [Nonempty (V ⊕ E)]
  {U : Pot M} {F : C.Fam M 0} {L : Label M 0}
  {W : InnerJ α M} {H : Law M V E} {P : PotJ α U} {A : Old V E U}
  {K : LabelJ α L} {B : Coef V E L} {R : FamJ α F} {S : Layers V E U F} {r : ℝ} {b : ℕ}
  (pk : ℝ → V ⊕ E → Pick α V E) (hc : ∀ u c, (pk u c).channel = c) (hu : ∀ u c, (pk u c).t = u)
include hc hu

theorem averages_of_moments (hw : ∀ u c, InputFits (pk u c) W H) (hp : ∀ u c, PotFits (pk u c) P A)
    (hk : ∀ u c, LabelFits (pk u c) K B)
    (hl : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), FH.R5.TCl L.anchor r q)
    (hm : TrialMoments W P K r) : Averages H A B r := by
  constructor
  · intro ω G hx
    exact First.integrable_of_fits pk hc hu
      (fun u c => Eventually.of_forall fun q => Fits.sum fun i _ => trial_fits (hw u c) (hp u c) (hk u c) q i ω G)
      (hm.trials ω G hx)
  · filter_upwards [hl, hm.lists] with q hq h
    intro ω G hx i ha
    have m := h hq i ω G hx ha
    have fit : ∀ u c θ, ∀ᵐ γ ∂M.ker 0 (q.2 i) (L.marks θ.1) (M.ext (q.2 i) ω G),
        Fits (pk u c) (markedJ W P K q i θ γ) (integrand H A B q i (M.ext (q.2 i) ω G) θ γ) := by
      intro u c θ
      filter_upwards [inside_fits (hw u c) (hp u c) ha (L.marks θ.1)] with γ hγ
      unfold markedJ integrand
      rw [earlier_real]
      exact (hγ.mul (hk u c γ _ θ.1 θ.2)).mul (Fits.fixed _ _)
    refine ⟨First.integrable_of_fits pk hc hu (fun u c => inside_fits (hw u c) (hp u c) ha ∅) m.den,
      First.integrable_of_fits pk hc hu
        (fun u c => Eventually.of_forall fun θ => Fits.mean (fit u c θ)) m.outer, ?_⟩
    filter_upwards [m.inner] with θ hθ
    exact First.integrable_of_fits pk hc hu (fun u c => fit u c θ) hθ

/-- The first-order integrability at every stage follows from that of the
jets, through any family of coordinates which reads all primitives. -/
theorem samples_of_moments {c : Cst} {R₀ : ℝ} {m : ℕ} {Z : Marks V E F}
    (hw : ∀ u c, InputFits (pk u c) W H) (hf : ∀ u c, StartFits (pk u c) R Z)
    (hl : ∀ j < m, ∀ a, Elig (2^j) ((stage c R₀ F j).2.lab a) →
      ∀ᵐ q ∂M.trLaw ((stage c R₀ F j).2.lab a).anchor (c.Rj R₀ j) (M.nT 0 (c.Rj R₀ j)),
        FH.R5.TCl ((stage c R₀ F j).2.lab a).anchor (c.Rj R₀ j) q)
    (hm : PrefixMoments W c R₀ R m) : Samples c R₀ H Z m := by
  intro j hj a ha
  exact averages_of_moments pk hc hu hw (fun u x => (stage_fits (hw u x) (hf u x) c R₀ j).1)
    (fun u x => (stage_fits (hw u x) (hf u x) c R₀ j).2 a) (hl j hj a ha) (hm j hj a ha)

end Cube

namespace Physical
open Cube FH.PA FH.PB FH.R6 FH.HI FH.C86B
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool} {k n : ℕ} {s t : ℝ}
local notation "𝕄" => pmC d J P hor

def held (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) (k : ℕ) (s t : ℝ) :
    Law (pmC d J P hor) (HI.Site d) (Link d) where
  proxy Q e γ G := readAt (hold s t) ((micro d J P hor k).proxy Q e γ G)
  wall Q e g u v := (micro d J P hor k).wall Q e g (hold s t u) (hold s t v)

local notation "ℍ" => held d J P hor k s t
local notation "ρ" => fun (z : MkB d J) (g : HI.Site d → ℝ) (u v : ℝ) =>
  markerRow (d := d) (J := J) k z g (hold s t u) (hold s t v)

variable (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
include hs hst ht

theorem held_unmarked (hk : k < J) (Q : CbB d J) (e : ExB d J) :
    ∀ᵐ γ ∂(𝕄).ker 0 Q ∅ e, CellLaw Link.fst Link.snd ((ℍ).proxy Q e γ ∅) ((ℍ).wall Q e) := by
  filter_upwards [unmarked_wall (hor := hor) (P := P) hk Q e] with γ h
  intro g u v _ huv _
  exact h g _ _ (hold_mem hs hst ht u).1 (hold_mono hst huv) (hold_mem hs hst ht v).2

theorem held_marked {L : Label (pmC d J P hor) 0} {A : Coef (HI.Site d) (Link d) L}
    (hk : k < J) {Q : CbB d J} (e : ExB d J) (hc : Contained L) (hd : ∀ x ∈ L.S, 0 < (𝕄).depth Q x)
    (ha : Coef.Cancels Link.fst Link.snd (ρ) A) (θ : L.Θ) :
    ∀ᵐ γ ∂(𝕄).ker 0 Q (L.marks θ.1) e, (A.val γ (L.marks θ.1) θ.1 θ.2).base ≠ 0 →
      CellLaw Link.fst Link.snd
        ((ℍ).proxy Q e γ (L.marks θ.1) + A.mark γ (L.marks θ.1) θ.1 θ.2) ((ℍ).wall Q e) := by
  have hg : ∀ z ∈ (L.marks θ.1 : Finset (MkB d J)), 0 < dep Q.1 z.cell :=
    fun z hz => hd _ (hc θ.1 z hz)
  filter_upwards [on_kernel P hg e] with γ h
  intro hn g u v hu huv hv
  have hi : InternalMarks 𝕄 (L.marks θ.1) := fun z hz => not_not_intro (h.source z hz)
  rw [defect_add, ha _ _ _ _ hn hi g u v hu huv hv]
  have hp := proxy_wall (hor := hor) hk (Q := Q) (γ := γ) h g (hold s t u) (hold s t v)
    (hold_mem hs hst ht u).1 (hold_mono hst huv) (hold_mem hs hst ht v).2
  change defect Link.fst Link.snd ((micro d J P hor k).proxy Q e γ (L.marks θ.1)) g
    (hold s t u) (hold s t v) + _ = _
  rw [hp]
  exact add_neg_cancel_right _ _

variable {U : Pot (pmC d J P hor)} {L : Label (pmC d J P hor) 0} {F : C.Fam (pmC d J P hor) 0}
  {Y : Old (HI.Site d) (Link d) U} {A : Coef (HI.Site d) (Link d) L} {R : ℝ} {W j : ℕ}

theorem held_inputs [Finite U.ι] (hk : k < J) {q : Tr 𝕄 n} {i : Fin n} {e : (𝕄).Ext}
    (hp : Y.Agrees) (hc : Contained L) (ha : A.Cancels Link.fst Link.snd (ρ))
    (hd : CY.DrDeep (q.2 i) L.S) (hne : Dint (g := 0) U 0 (q.2 i) e ≠ 0)
    (hi : Integrals ℍ Y A q i e) : Inputs ℍ Y A Link.fst Link.snd q i e := by
  refine ⟨den_ne_zero ℍ (unit P hor d J) hp hne, hi.den,
    Eventually.of_forall fun _ => First.summableAt_finite _,
    held_unmarked hs hst ht hk _ _, hi.aux, hi.num,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => First.summableAt_finite _,?_⟩
  refine Eventually.of_forall fun θ => ?_
  filter_upwards [held_marked hs hst ht hk e hc hd ha θ] with ω hw
  intro hn
  apply hw
  dsimp only [Cube.integrand] at hn
  rw [First.base_mul, First.base_mul] at hn
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2

theorem held_side [Finite U.ι] (hk : k < J) (j : ℕ)
    {S : Layers (HI.Site d) (Link d) U F} (hp : S.old.Agrees)
    (hm : S.Marked Link.fst Link.snd (ρ)) (hf : FiniteMass F)
    (hb : Standard U F R W) (hi : S.Integrable ℍ R W) : S.Side ℍ R W j Link.fst Link.snd := by
  haveI : Finite (Vpot U F R W j).ι := hf.elig W
  refine ⟨hb.prob, fun i he => ⟨(hi i he).gain, ?_⟩, fun _ _ _ => First.summableAt_finite _⟩
  filter_upwards [(hi i he).ae, hb.deep i he, hb.den i he] with q htq hdq hnq
  intro ω G hx l hl
  exact held_inputs hs hst ht hk hp (hb.contained i) (hm i) (hdq l) (hnq ω G hx l hl) (htq ω G hx l hl)

#print axioms First.integrable_of_fits
#print axioms averages_of_moments
#print axioms samples_of_moments
#print axioms held_marked
#print axioms held_side
end Physical
end FH.C86P
