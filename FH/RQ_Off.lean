/-
One convention for the whole h13 side when only the retained histories are
controlled (`TestBridge`): every correction is set to 0 off
`Tq d J = NP.General.chosen 0 d J` (simple clocks, no free pin). `Tq` is measurable
and has full measure for `muB P J 0 ∅`. The measure `Interface.law`, the number
`Interface.Zeff` and the jet `Interface.effJ` are UNCHANGED (`law_off`, `Zeff_off`, `effJ_off`).

  Tq      the retained histories
  cutJ    a jet potential set to 0 off Tq;   potO    the cut of `Interface.potN`
  scalO   the cut of the scalar potential `Interface.scalN` (`potO_proj`)
  partO, coreO, corrO, wchO   the cuts of `part`, `C86.core`, `C86Q.corr`, `C86Q.wch`
  pathO   `C86Q.path` with these: same Ω, ℙ, J, K. Equal to it on Tq.
-/
import FH.RQ_Torus
import FH.C86Q_Path
open MeasureTheory Filter Topology FH.C
set_option linter.unusedSectionVars false
noncomputable section
namespace RQ
open FH Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.RiskH
open FH.C86Q (Couplings corr chO onLink evs var)

/-- the retained histories -/
abbrev Tq (d J : ℕ) [NeZero d] [NeZero J] : Set (HB d J) := NP.General.chosen 0 d J

theorem Tq_meas (P : Params) (d J : ℕ) [NeZero d] [NeZero J] : MeasurableSet (Tq d J) :=
  (NP.General.cover 0 d J P true).ms

theorem Tq_ae (P : Params) (d J : ℕ) [NeZero d] [NeZero J] : ∀ᵐ γ ∂muB P J 0 ∅, γ ∈ Tq d J :=
  (NP.General.cover 0 d J P true).mu ∅

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
  {T E : Type} [Fintype T] [Fintype E] (c : Cst) (R₀ : ℝ)

section cut
variable {P hor d J} {α : Type} {U : Pot (pmC d J P hor)}
def cutJ (Y : PotJ α U) : PotJ α U := ⟨fun a γ G => if γ ∈ Tq d J then Y.val a γ G else 0⟩
def cutU (U : Pot (pmC d J P hor)) : Pot (pmC d J P hor) :=
  ⟨U.ι,U.sup,fun a γ G y => if γ ∈ Tq d J then U.val a γ G y else 0,U.gen⟩

theorem cutJ_in {Y : PotJ α U} {a} {γ : HB d J} {G} (h : γ ∈ Tq d J) : (cutJ Y).val a γ G = Y.val a γ G := if_pos h
theorem cutJ_out {Y : PotJ α U} {a} {γ : HB d J} {G} (h : γ ∉ Tq d J) : (cutJ Y).val a γ G = 0 := if_neg h

theorem cutJ_on (Y : PotJ α U) (X) (γ : HB d J) (G) :
    (cutJ Y).on X γ G = if γ ∈ Tq d J then Y.on X γ G else 0 := by
  by_cases h : γ ∈ Tq d J
  · rw [if_pos h]
    unfold PotJ.on PotJ.read
    simp only [cutJ_in h]
  · rw [if_neg h]
    unfold PotJ.on PotJ.read
    simp only [cutJ_out h, ite_self]
    funext u
    simp [sumJ]

theorem cutU_on (U : Pot (pmC d J P hor)) (X y) (γ : HB d J) (G) :
    (cutU U).on X y γ G = if γ ∈ Tq d J then U.on X y γ G else 0 := by
  by_cases h : γ ∈ Tq d J
  · rw [if_pos h]
    refine tsum_congr fun a => ?_
    change (if _ then _ else (if γ ∈ Tq d J then _ else _)) = _
    rw [if_pos h]; rfl
  · rw [if_neg h]
    refine (tsum_congr fun a => ?_).trans tsum_zero
    change (if _ then _ else (if γ ∈ Tq d J then _ else _)) = _
    rw [if_neg h, ite_self]
end cut

/-- **the jet potential, 0 off the retained histories** -/
def potO (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (N : ℕ) :=
  cutJ (P := P) (hor := hor) (Interface.potN b ε P hor d J c R₀ r ρ τ N)
def scalO (N : ℕ) : Pot (pmC d J P hor) := cutU (Interface.scalN b ε P hor d J c R₀ N)

variable (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (N : ℕ)

/-- at zero probes `potO` is `scalO` -/
theorem potO_proj (a) (γ : HB d J) (G) :
    Jet.zeroProbe ((potO b ε P hor d J c R₀ r ρ τ N).val a γ G) = (scalO b ε P hor d J c R₀ N).val a γ G 0 := by
  change Jet.zeroProbe (if γ ∈ Tq d J then _ else _) = if γ ∈ Tq d J then _ else _
  split
  · exact (C86Z.Physical.torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1 a γ G
  · exact map_zero _

/-- **the effective jet does not change** -/
theorem effJ_off : (intJ (muB P J 0 ∅) fun γ => Interface.wholeJ d J r ρ γ *
      expJ ((potO b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅)) = Interface.effJ b ε P hor d J c R₀ r ρ τ N := by
  funext u
  refine integral_congr_ae ?_
  filter_upwards [Tq_ae P d J] with γ h
  unfold potO
  rw [cutJ_on, if_pos h]

/-- **the normalization does not change** -/
theorem Zeff_off : ∫ γ, Real.exp ((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re ∂muB P J 0 ∅ =
    Interface.Zeff b ε P hor d J c R₀ N := by
  refine integral_congr_ae ?_
  filter_upwards [Tq_ae P d J] with γ h
  unfold scalO
  rw [cutU_on, if_pos h]

/-- **the law does not change** -/
theorem law_off : (muB P J 0 ∅).withDensity (fun γ => ENNReal.ofReal
      (Real.exp ((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re / Interface.Zeff b ε P hor d J c R₀ N)) =
    Interface.law b ε P hor d J c R₀ N := by
  refine withDensity_congr_ae ?_
  filter_upwards [Tq_ae P d J] with γ h
  unfold scalO
  rw [cutU_on, if_pos h]

theorem law_ae : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, γ ∈ Tq d J := C86.law_ac.ae_le (Tq_ae P d J)

/-! ### the path -/
variable (h₂ : 2 ≤ d)

/-- the first response of the correction -/
def partO (k : ℕ) (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    Kernels (HI.Site d) (Link d) :=
  if γ ∈ Tq d J then C86P.Physical.part b ε P hor d J c.κ c R₀ N h₂ k pk γ G else 0

/-- `C86.core` with the cut correction -/
def coreO (k : ℕ) (γ : HB d J) : Kernels (HI.Site d) (Link d) :=
  C86P.Physical.frame γ.1 k + partO b ε P hor d J c R₀ N h₂ k
    (fun a => ¬ Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) Finset.univ) γ ∅

variable {b ε hor d} (q : Couplings b ε hor d)
def corrO (k : ℕ) (s t : ℝ) (ch : Fin 3) (i : Link d) (γ : HB d J) : ℝ :=
  if γ ∈ Tq d J then corr P J c R₀ N q h₂ k s t ch i γ else 0
def wchO (ch : Fin 3) (i : Link d) (k : ℕ) (t : ℝ) (γ : HB d J) : ℝ :=
  evs (fun a => chO q ch a i) k 0 t γ.1 + corrO P J c R₀ N h₂ q k 0 t ch i γ

/-- **the path of group B of H.13 (modules C86*) with cut corrections** -/
def pathO : HR.Path d where
  Ω := HB d J
  ℙ := Interface.law b ε P hor d J c R₀ N
  J := J
  K i k t γ := evs (onLink i) k 0 t γ.1
  A := wchO P J c R₀ N h₂ q 0
  C := wchO P J c R₀ N h₂ q 1
  Dl i k t γ := var (fun ch u => corrO P J c R₀ N h₂ q k 0 u ch i γ) t
  B x k t γ := (coreO b ε P hor d J c R₀ N h₂ k γ).1 x t
  Bl x k t γ := limUnder (𝓝[<] t) fun s => (coreO b ε P hor d J c R₀ N h₂ k γ).1 x s
  jet _ := 0
  stage _ := 0

variable {P J c R₀ N h₂}
theorem corrO_in {k s t ch i} {γ : HB d J} (h : γ ∈ Tq d J) :
    corrO P J c R₀ N h₂ q k s t ch i γ = corr P J c R₀ N q h₂ k s t ch i γ := if_pos h
theorem coreO_in {k} {γ : HB d J} (h : γ ∈ Tq d J) :
    coreO b ε P hor d J c R₀ N h₂ k γ = C86.core b ε P hor d J c R₀ N h₂ k γ := by
  unfold coreO partO
  rw [if_pos h]
  rfl

/-- all primitives of the two paths agree on the retained histories -/
theorem pathO_in {γ : HB d J} (h : γ ∈ Tq d J) :
    let Q := FH.C86Q.path b ε P hor d J c R₀ N q h₂
    let Q' := pathO P J c R₀ N h₂ q
    (∀ i k t, Q'.A i k t γ = Q.A i k t γ) ∧ (∀ i k t, Q'.C i k t γ = Q.C i k t γ) ∧
    (∀ i k t, Q'.Dl i k t γ = Q.Dl i k t γ) ∧ (∀ x k t, Q'.B x k t γ = Q.B x k t γ) ∧
    ∀ x k t, Q'.Bl x k t γ = Q.Bl x k t γ := by
  intro Q Q'
  have e (ch i k t) : wchO P J c R₀ N h₂ q ch i k t γ = FH.C86Q.wch P J c R₀ N q h₂ ch i k t γ := by
    unfold wchO FH.C86Q.wch
    rw [corrO_in q h]
  refine ⟨e 0,e 1,fun i k t => ?_,fun x k t => ?_,fun x k t => ?_⟩
  · change var _ t = var _ t
    congr 1
    funext ch u
    exact corrO_in q h
  · change (coreO b ε P hor d J c R₀ N h₂ k γ).1 x t = _
    rw [coreO_in h]; rfl
  · change limUnder _ (fun s => (coreO b ε P hor d J c R₀ N h₂ k γ).1 x s) = _
    rw [coreO_in h]; rfl
end RQ
#print axioms RQ.effJ_off
#print axioms RQ.Zeff_off
#print axioms RQ.law_off
#print axioms RQ.potO_proj
#print axioms RQ.pathO_in
