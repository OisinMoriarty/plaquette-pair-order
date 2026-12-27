/-
C86Q_TEvents. `C86Q.resp_split`, `raw_eq`, `resp_sum` at the retained histories.
Input: `RQ.EarlierT` and the moments `MomR` there. The recursion is run on
`keep (pmC d J P hor) T`; the resulting relation between the legs of the jets is
carried back by `RQ.fibre_carry`.
-/
import FH.C86Q_TKeep

open MeasureTheory Filter FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.C86Q.TT
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.RiskH.NP.Part
open FH.C86P.Physical (Lists)
open RQ (resW resP resL resF resS TrialT EarlierT)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E : Type} [Fintype E]

/-- the retained histories -/
abbrev Ts (d J : ℕ) [NeZero d] [NeZero J] : Set (HB d J) := FH.RiskH.NP.General.chosen 0 d J
abbrev cov (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] := FH.RiskH.NP.General.cover 0 d J P hor

theorem regular (h : EarlierT b ε P hor d J c R₀ A N) :
    Cube.Regular c R₀ (fam (Ts d J) (C86Z.Physical.init b ε P hor d J c.κ)) N :=
  fun i hi => Cube.standard (c := R6.CN.thin c A) (h i hi)

/-- `Interface.Moments` at the retained histories -/
def MomP (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T' E : Type} [Fintype T'] [Fintype E]
    (c : Cst) (R₀ : ℝ) (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (N : ℕ) : Prop :=
  MomT (Ts d J) (C86Z.Physical.inside P hor d J r ρ 0) c R₀ (C86Z.Physical.primaryJ b ε P hor d J c.κ r τ 0) N

theorem momP_of {T' : Type} [Fintype T'] {r : Readout J T'} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {h : ℕ → ℝ}
    (o : RQ.OutT b ε P hor d J c A R₀ r ρ τ h N) : MomP b ε P hor d J c R₀ r ρ τ N :=
  fun j hj a ha => o.moments j hj ⟨a,ha⟩

def MomR (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (s : Slope b ε hor d) (Y : E → Slope b ε hor d) : Prop :=
  MomP b ε P hor d J c R₀ (noRead J) (relO s Y) (relV s Y) N

variable {s : Slope b ε hor d} {Y : E → Slope b ε hor d}

theorem lists_of (h : EarlierT b ε P hor d J c R₀ A N) :
    Lists c R₀ (fam (Ts d J) (C86Z.Physical.init b ε P hor d J c.κ)) N := by
  intro j hj a ha
  exact ((h j hj).side.trial _).2.mono fun q hq => hq

set_option maxHeartbeats 1600000 in
theorem rel_through (hD : D.Good) (hs : Splits s Y) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomR b ε P hor d J c R₀ N s Y) :
    Cube.Through (M := keep (pmC d J P hor) (Ts d J)) c R₀ (lawT (Ts d J) (law P J step (ends s) Y))
      (marksT (Ts d J) (marks (P := P) (J := J) (c := c) step (ends s) Y)) (src (E := E)) dst N := by
  have hr := regular he
  have hl := lists_of he
  have v := cov P hor d J
  let F₀ := fam (Ts d J) (C86Z.Physical.init b ε P hor d J c.κ)
  let H := lawT (Ts d J) (law P J step (ends s) Y)
  let Z := marksT (Ts d J) (marks (P := P) (J := J) (c := c) step (ends s) Y)
  have uu : Cube.UnitDensity (keep (pmC d J P hor) (Ts d J)) := fun Q ω => C86P.Physical.unit P hor d J Q ω.1
  have rs : Cube.RealStart F₀ := fun a ω G θ t => C86P.Physical.realStart b ε P hor d J c.κ hD a ω.1 G θ t
  have fs : Cube.FiniteMass F₀ := ⟨(C86P.Physical.finiteStart b ε P hor d J c.κ).pos,(C86P.Physical.finiteStart b ε P hor d J c.κ).small⟩
  intro j hj
  obtain ⟨hjF,hjU⟩ := Cube.stage_finite fs c R₀ j
  have h0 : (Cube.run c R₀ H Z 0).Marked (src (E := E)) dst (fun _ => 0) := by
    intro a ω G θ t _ _ g u v _ _ _
    refine (marks_balance step hs a ω.1 G θ t g u v).trans ?_
    simp
  have hmk := Cube.run_marked c R₀ H _ h0 (J := j) (fun i hi => (hr i (hi.trans hj)).contained)
  have hsm := Cube.samples_of_moments (H := H) (Z := Z)
    (fun u x => rpick 0 u x) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun u x => fits_in v.ms (r_in 0 u x)) (fun u x => fits_out (r_out hD 0 u x)) hl (prefix_back v hm)
  have hag := (Cube.run_agrees c R₀ H Z uu rs j).1
  haveI : Finite (Vpot (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2 (c.Rj R₀ j) (2^j) j).ι := hjF.elig _
  refine ⟨(hr j hj).prob, fun i he => ⟨(hsm j hj i he).gain, ?_⟩, fun _ _ _ => First.summableAt_finite _⟩
  filter_upwards [(hsm j hj i he).ae, (hr j hj).den i he, (hr j hj).deep i he] with q htq hnq hdq
  intro ω G hx l hl'
  have hi := htq ω G hx l hl'
  refine ⟨Cube.den_ne_zero _ uu hag (hnq ω G hx l hl'), hi.den,
    Eventually.of_forall fun _ => First.summableAt_finite _,
    Eventually.of_forall fun ω' g u v _ _ _ => law_balance (P := P) (J := J) step hs (q.2 l) ((pmC d J P hor).ext (q.2 l) ω.1 G) ω'.1 ∅ g u v, hi.aux, hi.num,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => First.summableAt_finite _, ?_⟩
  refine Eventually.of_forall fun θ => ?_
  have hg : ∀ z ∈ (((stage c R₀ F₀ j).2.lab i).marks θ.1 : Finset (MkB d J)), 0 < dep (q.2 l).1 z.cell :=
    fun z hz => hdq l _ ((hr j hj).contained i θ.1 z hz)
  have on := RQ.ae_val v.ms (C86B.on_kernel P hg ((pmC d J P hor).ext (q.2 l) ω.1 G))
  refine on.mono fun ω' hlive => ?_
  intro hn g u v hu huv hv
  dsimp only [Cube.integrand] at hn
  rw [First.base_mul, First.base_mul] at hn
  have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have him : Cube.InternalMarks (keep (pmC d J P hor) (Ts d J)) (((stage c R₀ F₀ j).2.lab i).marks θ.1) :=
    fun z hz => not_not_intro (hlive.source z hz)
  have lb := law_balance (P := P) (J := J) step hs (q.2 l) ((pmC d J P hor).ext (q.2 l) ω.1 G) ω'.1
    (((stage c R₀ F₀ j).2.lab i).marks θ.1) g u v
  rw [C86P.defect_add]
  refine (congrArg₂ (· + ·) lb (hmk i _ _ _ _ hb him g u v hu huv hv)).trans ?_
  simp [lawT, law]

/-- the relation, between the legs of one jet -/
def LegRel (E : Type) [Fintype E] (x : Jet (C86Z.Coord Empty (Pl d) (Lab E))) : Prop :=
  singletonCF 0 (.inr (late 1,.inl true)) x - singletonCF 0 (.inr (late 0,.inl true)) x =
    ∑ e : E, -Complex.I * (singletonCF 0 (.inr (late 1,.inr e)) x - singletonCF 0 (.inr (late 0,.inr e)) x)

set_option maxHeartbeats 1600000 in
theorem rel_keep (hD : D.Good) (hs : Splits s Y) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomR b ε P hor d J c R₀ N s Y) (pk) (ω : (keep (pmC d J P hor) (Ts d J)).Hist) (G : ML (keep (pmC d J P hor) (Ts d J))) :
    LegRel E (fibre (stageJ (resW (Ts d J) (C86Z.Physical.inside P hor d J (noRead J) (relO s Y) 0)) c R₀
      (resF (Ts d J) (C86Z.Physical.primaryJ b ε P hor d J c.κ (noRead J) (relV s Y) 0)) N).pot pk ω G) := by
  have v := cov P hor d J
  let F₀ := fam (Ts d J) (C86Z.Physical.init b ε P hor d J c.κ)
  have fs : Cube.FiniteMass F₀ := ⟨(C86P.Physical.finiteStart b ε P hor d J c.κ).pos,(C86P.Physical.finiteStart b ε P hor d J c.κ).small⟩
  haveI := (Cube.stage_finite fs c R₀ N).2
  have hn := neutral_iff.mp (fibre_neutral (Cube.run_good c R₀ _ _ (src (E := E)) dst
    (rel_through hD hs he hm)).1 pk ω G) (fun x => if x then 1 else 0) 0 1 le_rfl zero_le_one le_rfl
  set K := (realFibre (Cube.run c R₀ (lawT (Ts d J) (law P J step (ends s) Y))
    (marksT (Ts d J) (marks (P := P) (J := J) (c := c) step (ends s) Y)) N).old pk ω G).dir with hK
  have fit (u : ℝ) (x : Bool ⊕ E) := ((stage_fits (fits_in v.ms (r_in (s := s) (Y := Y) (P := P) (J := J) 0 u x))
    (fits_out (S := Ts d J) (r_out (P := P) (J := J) (c := c) (s := s) (Y := Y) hD 0 u x)) c R₀ N).1.fibre pk ω G).leg
  set x := fibre (stageJ (resW (Ts d J) (C86Z.Physical.inside P hor d J (noRead J) (relO s Y) 0)) c R₀
      (resF (Ts d J) (C86Z.Physical.primaryJ b ε P hor d J c.κ (noRead J) (relV s Y) 0)) N).pot pk ω G
  have f1 (u : ℝ) : singletonCF 0 (Sum.inr (late u,.inl true)) x = (K.1 true u : ℂ) := fit u (.inl true)
  have f2 (u : ℝ) (e : E) : singletonCF 0 (Sum.inr (late u,.inr e)) x = Complex.I * (K.2 e u : ℂ) := fit u (.inr e)
  unfold LegRel
  rw [f1, f1]
  simp only [f2]
  have hn' : K.1 true 1 - K.1 true 0 = ∑ e, (K.2 e 1 - K.2 e 0) := by
    change C86P.defect _ _ K _ 0 1 = 0 at hn
    simp only [C86P.defect, src, dst, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      sub_zero, one_mul, zero_mul, add_zero] at hn
    exact sub_eq_zero.mp hn
  rw [← Complex.ofReal_sub, hn', Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_sub]

theorem rel_legs (hD : D.Good) (hs : Splits s Y) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomR b ε P hor d J c R₀ N s Y) (pk) (γ : HB d J) (hγ : γ ∈ Ts d J) (G) :
    LegRel E (fibre (Interface.potN b ε P hor d J c R₀ (noRead J) (relO s Y) (relV s Y) N) pk γ G) :=
  RQ.fibre_carry (cov P hor d J) _ _ c R₀ N (LegRel E) (rel_keep hD hs he hm) pk γ hγ G

/-- **Linearity in the slope at the retained histories.** -/
theorem resp_split (hD : D.Good) (hs : Splits s Y) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomR b ε P hor d J c R₀ N s Y)
    (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (hγ : γ ∈ Ts d J) (G : ML (pmC d J P hor)) :
    (raw b ε P hor d J c R₀ N s pk γ G).1 () 0 = ∑ e, resp b ε P hor d J c R₀ N (Y e) pk γ G := by
  have hn := rel_legs hD hs he hm pk γ hγ G
  have l1 : late 1 = true := by simp [late]
  have l0 : late 0 = false := by simp [late]
  have h1 := leg_real (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (e' := ((late 1,.inl true) : Lab E)) (rel_carries s Y _) pk γ G
  have h2 (e : E) := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (e' := ((late 1,.inr e) : Lab E)) (rel_carries s Y _) pk γ G
  have z1 := leg_real (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (e' := ((late 0,.inl true) : Lab E)) (rel_carries s Y _) pk γ G
  have z2 (e : E) := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (e' := ((late 0,.inr e) : Lab E)) (rel_carries s Y _) pk γ G
  rw [show sl s Y (late 1,.inl true) = s by simp [sl, l1, ends]] at h1
  simp only [show ∀ e, sl s Y (late 1,.inr e) = Y e from fun e => by simp [sl, l1]] at h2
  rw [show sl s Y (late 0,.inl true) = Slope.zero by simp [sl, l0], (zero_resp hD pk γ G).1] at z1
  simp only [show ∀ e, sl s Y (late 0,.inr e) = Slope.zero from fun e => by simp [sl, l0], (zero_resp hD pk γ G).2] at z2
  unfold LegRel at hn
  rw [h1, z1] at hn
  simp only [h2, z2, Complex.ofReal_zero, mul_zero, sub_zero] at hn
  apply Complex.ofReal_injective
  rw [hn, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem raw_eq (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomR b ε P hor d J c R₀ N s (fun _ : Unit => s))
    (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (hγ : γ ∈ Ts d J) (G : ML (pmC d J P hor)) :
    (raw b ε P hor d J c R₀ N s pk γ G).1 () 0 = resp b ε P hor d J c R₀ N s pk γ G := by
  simpa using resp_split hD (Y := fun _ : Unit => s) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ he hm pk γ hγ G

theorem resp_sum (hD : D.Good) (hs : Splits s Y) (he : EarlierT b ε P hor d J c R₀ A N)
    (hm : MomR b ε P hor d J c R₀ N s Y)
    (h1 : MomR b ε P hor d J c R₀ N s (fun _ : Unit => s))
    (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (hγ : γ ∈ Ts d J) (G : ML (pmC d J P hor)) :
    resp b ε P hor d J c R₀ N s pk γ G = ∑ e, resp b ε P hor d J c R₀ N (Y e) pk γ G :=
  (raw_eq hD he h1 pk γ hγ G).symm.trans (resp_split hD hs he hm pk γ hγ G)

#print axioms resp_split
#print axioms resp_sum
end FH.C86Q.TT
