/-
H.8(b) at the retained histories from `EarlierT` (hence from `TestBridge`).
The first-order recursion `Cube.run` is carried out on the retained model, with the
restricted microscopic law; `RQ.fibre_carry` returns to the original jets.
-/
import FH.RQ_Off
import FH.RQ_Carry
open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
noncomputable section
namespace RQ
open FH Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.RiskH FH.RiskH.NP.Part
open FH.C86P.Cube (Law Marks)
open FH.C86F.Physical (times ordSlope verSlope pick Aux input_fits start_fits)
open FH.C86P.Physical (Lists two two_mem side? micro held heldInit)

section general
variable {M : PM} {V E' α : Type} [Fintype α] {S : Set M.Hist} {F : Fam M 0} {E : M.Ext → Prop}

def resH (S : Set M.Hist) (H : Law M V E') : Law (keep M S) V E' := ⟨fun Q e ω => H.proxy Q e ω.1,H.wall⟩
def resZ (S : Set M.Hist) (Z : Marks V E' F) : Marks (M := keep M S) V E' (fam S F) := fun a ω => Z a ω.1

theorem input_keep (v : Cover M 0 S E) {k : Pick α V E'} {W : InnerJ α M} {H : Law M V E'} (h : InputFits k W H) :
    InputFits (M := keep M S) k (resW S W) (resH S H) := fun Q e ha G => ae_val v.ms (h Q e ha G)

theorem start_keep {k : Pick α V E'} {R : FamJ α F} {Z : Marks V E' F} (h : StartFits k R Z) :
    StartFits (M := keep M S) k (resF S R) (resZ S Z) := fun a ω G θ s => h a ω.1 G θ s

theorem finite_keep (h : Cube.FiniteMass F) : Cube.FiniteMass (fam S F) := ⟨h.pos,h.small⟩
end general

section torus
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E] {c : Cst} {A R₀ : ℝ} {N : ℕ}
local notation "𝔽" => C86Z.Physical.init b ε P hor d J c.κ
local notation "𝕂" => keep (pmC d J P hor) (Tq d J)

theorem EarlierT.regular (h : EarlierT b ε P hor d J c R₀ A N) : Cube.Regular c R₀ (fam (Tq d J) 𝔽) N :=
  fun i hi => Cube.standard (c := R6.CN.thin c A) (h i hi)

theorem EarlierT.scalar (h : EarlierT b ε P hor d J c R₀ A N) : ScalarPrefix (fam (Tq d J) 𝔽) c R₀ N 0 :=
  fun j hj => scalar_of_single (c := R6.CN.thin c A) (h j hj)

/-- the moments on the retained model, for one probe family -/
def MomK (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ)
    (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (N : ℕ) : Prop :=
  PrefixMoments (M := keep (pmC d J P hor) (Tq d J)) (resW (Tq d J) (C86Z.Physical.inside P hor d J r ρ 0)) c R₀
    (resF (Tq d J) (C86Z.Physical.primaryJ b ε P hor d J c.κ r τ 0)) N

theorem unitK : Cube.UnitDensity 𝕂 := fun Q ω => C86P.Physical.unit P hor d J Q ω.1

section pair
variable {h₂ : 2 ≤ d} {k : ℕ} {hk : k < J} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)

set_option maxHeartbeats 3000000 in
include hs hst ht in
theorem throughK (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomK b ε P hor d J c R₀ (times k hk (two s t) (two_mem hs hst ht)) (ordSlope k (two s t) ρ)
      (verSlope b ε hor h₂ k (two s t) τ) N) :
    Cube.Through (M := 𝕂) c R₀ (resH (Tq d J) (held d J P hor k s t)) (resZ (Tq d J) (heldInit b ε P hor d J c.κ h₂ k s t))
      Link.fst Link.snd N := by
  have hr := he.regular
  have hl : Lists (M := 𝕂) c R₀ (fam (Tq d J) 𝔽) N := C86P.Physical.lists_of_scalar he.scalar
  intro j hj
  obtain ⟨hjF,hjU⟩ := Cube.stage_finite (M := 𝕂) (finite_keep (S := Tq d J) (C86P.Physical.finiteStart b ε P hor d J c.κ)) c R₀ j
  have h0 : (Cube.run (M := 𝕂) c R₀ (resH (Tq d J) (held d J P hor k s t)) (resZ (Tq d J) (heldInit b ε P hor d J c.κ h₂ k s t)) 0).Marked
      Link.fst Link.snd (fun (z : MkB d J) (g : HI.Site d → ℝ) (u v : ℝ) =>
        C86P.Physical.markerRow (d := d) (J := J) k z g (hold s t u) (hold s t v)) := by
    intro a ω G θ z hn hi g u v _ huv _
    exact C86P.Physical.startMarked b ε P hor d J c.κ h₂ k hD c R₀ a ω.1 G θ z hn hi g _ _
      (hold_mem hs hst ht u).1 (hold_mono hst huv) (hold_mem hs hst ht v).2
  have hmk := Cube.run_marked (M := 𝕂) c R₀ (resH (Tq d J) (held d J P hor k s t)) _ h0
    (J := j) (fun i hi => (hr i (hi.trans hj)).contained)
  haveI : Nonempty (HI.Site d ⊕ Link d) := ⟨.inl ((vP d).symm (0,0))⟩
  have v := NP.General.cover 0 d J P hor
  have hsm : Cube.Samples (M := 𝕂) c R₀ (resH (Tq d J) (held d J P hor k s t))
      (resZ (Tq d J) (heldInit b ε P hor d J c.κ h₂ k s t)) N := by
    refine Cube.samples_of_moments (fun u x => pick (E := E) 0 (side? u) u x) ?_ ?_ ?_ ?_ hl hm
    · intro u x; cases x <;> rfl
    · intro u x; cases x <;> rfl
    · intro u x
      refine input_keep v (input_fits 0 k hk (two s t) _ ρ (side? u) u _ ?_ x)
      intro Q e γ G
      rw [C86P.Physical.two_side]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro u x
      refine start_keep (start_fits 0 k hk (two s t) _ τ h₂ hD (side? u) u _ ?_ x)
      intro a γ G θ z
      rw [C86P.Physical.two_side]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hag := (Cube.run_agrees (M := 𝕂) c R₀ (resH (Tq d J) (held d J P hor k s t))
    (resZ (Tq d J) (heldInit b ε P hor d J c.κ h₂ k s t)) unitK
    (fun a ω G θ z => C86P.Physical.realStart b ε P hor d J c.κ hD a ω.1 G θ z) j).1
  haveI : Finite (Vpot (stage c R₀ (fam (Tq d J) 𝔽) j).1 (stage c R₀ (fam (Tq d J) 𝔽) j).2 (c.Rj R₀ j) (2^j) j).ι := hjF.elig _
  refine ⟨(hr j hj).prob, fun i hi => ⟨(hsm j hj i hi).gain, ?_⟩, fun _ _ _ => First.summableAt_finite _⟩
  filter_upwards [(hsm j hj i hi).ae, (hr j hj).den i hi, (hr j hj).deep i hi] with q htq hnq hdq
  intro ω G hx l hl'
  have hi' := htq ω G hx l hl'
  refine ⟨Cube.den_ne_zero _ unitK hag (hnq ω G hx l hl'), hi'.den,
    Eventually.of_forall fun _ => First.summableAt_finite _,
    ae_val v.ms (C86P.Physical.held_unmarked hs hst ht hk _ _), hi'.aux, hi'.num,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => First.summableAt_finite _, ?_⟩
  refine Eventually.of_forall fun θ => ?_
  have hg : ∀ z ∈ (((stage c R₀ (fam (Tq d J) 𝔽) j).2.lab i).marks θ.1 : Finset (MkB d J)), 0 < dep (q.2 l).1 z.cell :=
    fun z hz => hdq l _ ((hr j hj).contained i θ.1 z hz)
  filter_upwards [ae_val v.ms (C86B.on_kernel P hg ((pmC d J P hor).ext (q.2 l) ω.1 G))] with γ h
  intro hn g u w hu huw hw
  dsimp only [Cube.integrand] at hn
  rw [First.base_mul, First.base_mul] at hn
  have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have him : Cube.InternalMarks 𝕂 (((stage c R₀ (fam (Tq d J) 𝔽) j).2.lab i).marks θ.1) :=
    fun z hz => not_not_intro (h.source z hz)
  rw [C86P.defect_add, hmk i _ _ _ _ hb him g u w hu huw hw]
  have h' : C86B.On P (q.2 l).1 (((stage c R₀ (fam (Tq d J) 𝔽) j).2.lab i).marks θ.1 : Finset (MkB d J))
      ((pmC d J P hor).ext (q.2 l) ω.1 G) γ.1.1 := h
  have hp := C86P.Physical.proxy_wall (P := P) (J := J) (hor := hor) (k := k) hk (Q := q.2 l) (γ := γ.1) h' g (hold s t u) (hold s t w)
    (hold_mem hs hst ht u).1 (hold_mono hst huw) (hold_mem hs hst ht w).2
  refine (congrArg (· + -∑ z ∈ (((stage c R₀ (fam (Tq d J) 𝔽) j).2.lab i).marks θ.1 : Finset (MkB d J)),
    C86P.Physical.markerRow k z g (hold s t u) (hold s t w)) hp).trans ?_
  exact add_neg_cancel_right _ _
end pair

/-- the moments of the pairs of times, on the retained model -/
def PairK (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (h₂ : 2 ≤ d) (k : ℕ) (hk : k < J) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∀ s t (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1),
    MomK b ε P hor d J c R₀ (times k hk (two s t) (two_mem hs hst ht)) (ordSlope k (two s t) ρ)
      (verSlope b ε hor h₂ k (two s t) τ) N

variable {h₂ : 2 ≤ d} {k : ℕ} {hk : k < J} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

set_option maxHeartbeats 3000000 in
/-- **(H11) for the correction of any set of supports, at every retained history** -/
theorem part_conservesT (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : PairK b ε P hor d J c R₀ N h₂ k hk ρ τ)
    (pk : (stage c R₀ 𝔽 N).1.ι → Prop) (γ : HB d J) (hγ : γ ∈ Tq d J) (G : ML (pmC d J P hor)) :
    Conserves Link.fst Link.snd (C86P.Physical.part b ε P hor d J c.κ c R₀ N h₂ k pk γ G) := by
  intro g s t hs hst ht
  have v := NP.General.cover 0 d J P hor
  let W := C86Z.Physical.inside P hor d J (times k hk (two s t) (two_mem hs hst ht)) (ordSlope k (two s t) ρ) 0
  let R := C86Z.Physical.primaryJ b ε P hor d J c.κ (times k hk (two s t) (two_mem hs hst ht))
    (verSlope b ε hor h₂ k (two s t) τ) 0
  -- the identity, read on the jet
  let Φ : Jet (C86Z.Coord Bool (Pl d) (Aux Bool d E)) → Prop := fun Z => ∃ K : Kernels (HI.Site d) (Link d),
    (∀ (r : Bool) (u : ℝ), hold s t u = two s t r → ∀ x,
      singletonCF (pick (E := E) 0 r u x).i (pick (E := E) 0 r u x).a Z = (pick (E := E) 0 r u x).value K) ∧
    C86P.defect Link.fst Link.snd K g 0 1 = 0
  have key : Φ (C86Z.fibre (stageJ W c R₀ R N).pot pk γ G) := by
    refine fibre_carry v W R c R₀ N Φ ?_ pk γ hγ G
    intro pk ω G
    haveI := (Cube.stage_finite (M := 𝕂) (finite_keep (S := Tq d J) (C86P.Physical.finiteStart b ε P hor d J c.κ)) c R₀ N).2
    refine ⟨_,fun r u hu x => ?_,neutral_iff.mp (C86F.fibre_neutral (Cube.run_good (M := 𝕂) c R₀ _ _ Link.fst Link.snd
      (throughK hs hst ht hD he (hm s t hs hst ht))).1 pk ω G) g 0 1 le_rfl zero_le_one le_rfl⟩
    exact ((stage_fits (M := 𝕂) (input_keep v (input_fits 0 k hk (two s t) _ ρ r _ _
        (fun _ _ _ _ => by rw [← hu]; exact ⟨fun _ => rfl, fun _ => rfl⟩) x))
      (start_keep (start_fits 0 k hk (two s t) _ τ h₂ hD r _ _
        (fun _ _ _ _ _ => by rw [← hu]; exact ⟨fun _ => rfl, fun _ => rfl⟩) x))
      c R₀ N).1.fibre pk ω G).leg
  obtain ⟨K,hK,hn⟩ := key
  have real : ∀ (r : Bool) x, Fits (pick (E := E) 0 r (two s t r) x)
      (C86Z.fibre (stageJ W c R₀ R N).pot pk γ G)
      (realFibre (Cube.run c R₀ (micro d J P hor k) (C86P.Physical.init b ε P hor d J c.κ h₂ k) N).old pk γ G) := fun r x =>
    (stage_fits (input_fits 0 k hk (two s t) _ ρ r _ _ (fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x)
      (start_fits 0 k hk (two s t) _ τ h₂ hD r _ _ (fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x)
      c R₀ N).1.fibre pk γ G
  have hv : ∀ (r : Bool) (u : ℝ), hold s t u = two s t r →
      (∀ x, (C86P.Physical.part b ε P hor d J c.κ c R₀ N h₂ k pk γ G).1 x (two s t r) = K.1 x u) ∧
      ∀ e, (C86P.Physical.part b ε P hor d J c.κ c R₀ N h₂ k pk γ G).2 e (two s t r) = K.2 e u := by
    intro r u hu
    constructor
    · intro x
      have h := (real r (.inl x)).leg.symm.trans (hK r u hu (.inl x))
      exact Complex.ofReal_injective h
    · intro e
      have h := (real r (.inr e)).leg.symm.trans (hK r u hu (.inr e))
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
  obtain ⟨hx0,he0⟩ := hv false 0 hold_zero
  obtain ⟨hx1,he1⟩ := hv true 1 hold_one
  unfold C86P.defect at hn ⊢
  simp only [← hx0, ← hx1, ← he0, ← he1] at hn
  exact hn

/-- the cut correction is conserved at every history -/
theorem partO_conserves (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : PairK b ε P hor d J c R₀ N h₂ k hk ρ τ) (pk) (γ : HB d J) (G) :
    Conserves Link.fst Link.snd (partO b ε P hor d J c R₀ N h₂ k pk γ G) := by
  unfold partO
  split
  · next h => exact part_conservesT (hk := hk) (ρ := ρ) (τ := τ) hD he hm pk γ h G
  · intro g s t _ _ _
    exact C86P.defect_zero ..

/-- (H11) for W with the cut correction -/
theorem H8bT (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : PairK b ε P hor d J c R₀ N h₂ k hk ρ τ) {ν : Measure (HB d J)} (hν : ν ≪ muB P J 0 ∅) :
    ∀ᵐ γ ∂ν, Conserves Link.fst Link.snd (coreO b ε P hor d J c R₀ N h₂ k γ) := by
  filter_upwards [C86P.Physical.live_tilt P hν] with γ hγ
  exact (C86P.Physical.frame_conserves h₂ γ.2 hγ k).add (partO_conserves (hk := hk) (ρ := ρ) (τ := τ) hD he hm _ γ ∅)

/-- the input of H18 -/
theorem time_inputT (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : PairK b ε P hor d J c R₀ N h₂ k hk ρ τ) {Q : HR.Path d} (read : Q.Ω → HB d J)
    (hν : Measure.QuasiMeasurePreserving read Q.ℙ (Interface.law b ε P hor d J c R₀ N))
    (hB : ∀ᵐ ω ∂Q.ℙ, ∀ x t, 0 ≤ t → t ≤ 1 → Q.B x k t ω = (coreO b ε P hor d J c R₀ N h₂ k (read ω)).1 x t)
    (hC : ∀ᵐ ω ∂Q.ℙ, ∀ e t, 0 ≤ t → t ≤ 1 → Q.C e k t ω = (coreO b ε P hor d J c R₀ N h₂ k (read ω)).2 e t) :
    FH.Q84M.TimeInput Q k := by
  refine Or.inl (simultaneous_of_conserves ?_)
  filter_upwards [hν.ae (H8bT (hk := hk) (ρ := ρ) (τ := τ) hD he hm C86.law_ac),hB,hC] with ω h0 h1 h2
  exact h0.congr fun t ht ht' => ⟨fun x => (h1 x t ht ht').symm, fun e => (h2 e t ht ht').symm⟩
end torus
end RQ
#print axioms RQ.throughK
#print axioms RQ.part_conservesT
#print axioms RQ.H8bT
#print axioms RQ.time_inputT
