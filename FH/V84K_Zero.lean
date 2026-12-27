/-
V84K_Zero. H.8(a) for each single function of the expansion, at the retained
histories: the coefficients with a density leg have site sum zero in that leg.
The Ward induction of C86Z is run in the model of the retained histories, from
`RQ.EarlierT` and the probe condition only.
-/
import FH.V84K_DenLoc
import FH.C86Z_Finite

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84K
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.CY
open FH.RiskH.NP.Part RQ

section abstract
variable {M : PM} {S : Set M.Hist} {E : M.Ext → Prop} {F : Fam M 0} {T X α : Type} [Fintype α] [Fintype T] [Fintype X]

def resD (S : Set M.Hist) (D : Profiles F T) : Profiles (fam S F) T :=
  ⟨fun p => D.extra ⟨p.1,p.2⟩, fun Q ω => D.proxy Q ω.1, D.exterior⟩

theorem res_boundary (hS : MeasurableSet S) {D : Profiles F T} (hd : Boundary D) : Boundary (resD S D) := by
  intro Q e X' G I hX hI
  have hI' : FH.C86Z.Pack (F₀ := F) X' G I :=
    ⟨hI.inside, fun p hp => ⟨(hI.active p hp).1, by
      obtain ⟨ω, r⟩ := (hI.active p hp).2
      exact ⟨ω.1, r⟩⟩, hI.disjoint, hI.marks⟩
  exact ae_val (T := S) hS (hd Q e X' G I hX hI')

theorem res_inner {D : Profiles F T} {v : T → X → α} {w : T → ℂ} {W W' : InnerJ α M} (h : InnerLaw D v w W W') :
    InnerLaw (resD S D) v w (resW S W) (resW S W') := fun Q ω => h Q ω.1

theorem res_finite (h : FH.C86P.Cube.FiniteMass F) : FH.C86P.Cube.FiniteMass (fam S F) := ⟨h.1, h.2⟩
end abstract

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E : Type} [Fintype T] [Fintype E]

set_option maxHeartbeats 1000000 in
theorem res_primary (S : Set (HB d J)) {κ : ℝ} (r : Readout J T) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (p : Coord T (Pl d) E → ℂ) (w : T → ℂ) :
    FamLaw (resD S (C86Z.Physical.profiles b ε P hor d J κ r)) density w
      (resF S (C86Z.Physical.primaryJ b ε P hor d J κ r τ p))
      (resF S (C86Z.Physical.primaryJ b ε P hor d J κ r τ (translate density p w))) := by
  intro a
  refine ae_of_all _ fun θ => ?_
  by_cases h : ∃ (ω : S) (G : _) (s : _) (y : _), ((C86Z.Physical.init b ε P hor d J κ).lab a).f ω.1 G θ s y ≠ 0
  · right
    have ha : Active (F₀ := fam (M := pmC d J P hor) S (C86Z.Physical.init b ε P hor d J κ)) ⟨a,θ⟩ :=
      ⟨C86Z.Physical.prim_nonempty b ε P hor d J κ a,h⟩
    have h1 := Supports.single (resD S (C86Z.Physical.profiles b ε P hor d J κ r)).extra ha
    refine ⟨(C86Z.Physical.profiles b ε P hor d J κ r).extra ⟨a,θ⟩, h1, fun γ G s => ?_⟩
    exact path_ward (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ.1 G θ s (C86Z.Physical.turn 1))
      (fun t x => r.read t (FH.C86B.extra (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (κ := κ) ⟨a,θ⟩ x)) _ _ p w
  · push_neg at h
    left
    intro γ G s
    have e := h γ G s (C86Z.Physical.turn 1)
    constructor
    · change pathJ (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ.1 G θ s (C86Z.Physical.turn 1)) _ _ _ _ = 0
      rw [e]; exact path_zero ..
    · change pathJ (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ.1 G θ s (C86Z.Physical.turn 1)) _ _ _ _ = 0
      rw [e]; exact path_zero ..

/-- site sums of every density leg vanish, for each function of the potential -/
def ZeroT (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∀ a, ∀ ω ∈ Tz d J, ∀ G t, ZeroSum (density t) ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G)

/-- **H.8(a) for each function, from `EarlierT`.** -/
theorem zeroT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      ZeroT b ε P hor d J c R₀ N r ρ τ := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (FH.W13.Phys.B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (FH.W13.Phys.cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  intro ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N hN he
  have v := he 0 hN
  have cov := FH.RiskH.NP.General.cover 0 d J P hor
  have S := HS (M := keep (pmC d J P hor) (Tz d J)) (mGB d J) (moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (fam _ (C86Z.Physical.init b ε P hor d J c.κ)) N v.md v.hk
    fun j hj => by rw [FH.W13.Phys.stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (C86Z.Physical.inside P hor d J r ρ 0) :=
    fun j hj => FH.W13.Phys.weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu)
      (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have st := FH.W13.Phys.start (P := P) (J := J) hD e0 hd h4 (FH.B86S.slack_ok hc).1 hp
  rw [← h0] at st
  let Tt : Set (HB d J) := Tz d J
  let W := C86Z.Physical.inside P hor d J r ρ 0
  let H₀ := C86Z.Physical.primaryJ b ε P hor d J c.κ r τ 0
  have w0 : (resW Tt W).Proj 0 := fun Q ω => C86Z.Physical.inside_proj P hor d J r ρ Q ω.1
  have m : PrefixMoments (resW Tt W) (CN.thin c A) R₀ (resF Tt H₀) N :=
    moments_all S (le_max_left _ _) ((le_max_right R₁ _).trans hR) le_rfl w0
      (RQ.in_reg (FH.W13.Phys.in_reg (P := P) hp)) (fun j hj => RQ.weights cov (hw j hj)) (RQ.start st)
  have g : ScalarPrefix (fam Tt (C86Z.Physical.init b ε P hor d J c.κ)) (CN.thin c A) R₀ N 0 := fun j hj => by
    rw [FH.W13.Phys.stage_thin]
    exact scalar_of_single (c := CN.thin c A) (he j hj)
  have rd := g.ready (res_finite (C86Z.Physical.mass_init b ε P hor d J c.κ)) w0 (RQ.start st).proj m
  have key := (stage_law (res_boundary cov.ms (C86Z.Physical.boundary hD r)) (res_inner (S := Tt) (C86Z.Physical.inside_law r ρ 0 0))
    (res_primary Tt r τ 0 0) rd).1
  let p : RQ.Pack _ (keep (pmC d J P hor) Tt) → Prop := fun x' => ∀ a ω G (t : T), ZeroSum (density t : Pl d → Coord T (Pl d) E) (x'.2.pot.val a ω G)
  have key1 : p (resS Tt ⟨_,stageJ W (CN.thin c A) R₀ H₀ N⟩) :=
    (stages cov W H₀ (CN.thin c A) R₀ N) ▸ (show p ⟨_,_⟩ from fun a ω G t => (key a ω G).leg t)
  exact FH.W13.Phys.move_thin (W := W) (c := c) A (R₀ := R₀) (H := H₀) (k := N)
    (fun s => ∀ a, ∀ γ ∈ Tt, ∀ G (t : T), ZeroSum (density t : Pl d → Coord T (Pl d) E) (s.2.pot.val a γ G))
    (fun a γ hγ G t => key1 a ⟨γ,hγ⟩ G t)
end FH.V84K
#print axioms FH.V84K.zeroT
