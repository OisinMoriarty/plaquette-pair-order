/-
I1_Lin. Linearity of the actual jets in the density readout, at the retained
histories, from `RQ.EarlierT`: a linear relation between readouts passes to the
coefficients of every function (the induction of `V84K.zeroT`, zero charge).
-/
import FH.I1_Scale
import FH.V84K_Zero

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I1
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.CY FH.V84K
open FH.RiskH.NP.Part RQ

section abstract
variable {T X E S : Type} [Fintype T] [Fintype X] [Fintype E] [Fintype S]

/-- the slots of the relation at the site x -/
def rel (g : S → T) (x : X) (s : S) : Coord T X E := .inl (g s, x)

theorem ward0 {α Y : Type} [Fintype α] [Fintype Y] {v : Y → S → α} {A : Jet α} (h : ∀ x, ZeroSum (v x) A) : Ward v 0 0 A A :=
  fixed_iff.mpr ⟨rfl, h⟩

set_option maxHeartbeats 1000000 in
theorem path_zeroS {ι : Type*} [Fintype ι] (z : ℂ) (f : T → X → ℂ) (a : ι → ℂ) (h : ι → E → ℂ) (g : S → T)
    (hf : ∀ x, ∑ s, f (g s) x = 0) (x : X) : ZeroSum (rel g x) (pathJ z f a h (0 : Coord T X E → ℂ)) := by
  unfold pathJ
  refine Cov.scale _ ?_
  have w : ZeroSum (rel (E := E) g x) (C86Z.weight (exposure f) (0 : Coord T X E → ℂ)) := by
    have := cov_weight (rel (E := E) g x) (exposure f) 0
    rwa [show ∑ s, exposure (E := E) f (rel g x s) = 0 from hf x] at this
  refine w.mul (ZeroSum.prod fun i _ => ?_)
  unfold eventJ
  refine Cov.add (ZeroSum.base _ _) (zeroSum_iff.mpr fun j => ?_)
  have k := logCov_linear (rel (X := X) (E := E) g x) (eventOnly (h i)) j
  have hb : (Jet.base 0 : Jet (Coord T X E)) = 0 := map_zero Jet.scalar
  simpa [rel, eventOnly, hb] using k
end abstract

/-- no charges -/
def noProf {M : PM} (F : Fam M 0) (T : Type) : Profiles F T := ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩

set_option maxHeartbeats 1000000 in
theorem rel_primary {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
    {T E S' : Type} [Fintype T] [Fintype E] [Fintype S'] (S : Set (HB d J)) {κ : ℝ} (r : Readout J T)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (g : S' → T) (hg : ∀ F, ∑ s, r.read (g s) F = 0) :
    FamLaw (noProf (fam (M := pmC d J P hor) S (C86Z.Physical.init b ε P hor d J κ)) (Pl d))
      (fun x => rel (E := E) g x) 0
      (resF S (C86Z.Physical.primaryJ b ε P hor d J κ r τ 0)) (resF S (C86Z.Physical.primaryJ b ε P hor d J κ r τ 0)) := by
  intro a
  refine ae_of_all _ fun θ => ?_
  by_cases h : ∃ (ω : S) (G : _) (s : _) (y : _), ((C86Z.Physical.init b ε P hor d J κ).lab a).f ω.1 G θ s y ≠ 0
  · right
    have ha : Active (F₀ := fam (M := pmC d J P hor) S (C86Z.Physical.init b ε P hor d J κ)) ⟨a,θ⟩ :=
      ⟨C86Z.Physical.prim_nonempty b ε P hor d J κ a,h⟩
    have h1 := Supports.single (noProf (fam (M := pmC d J P hor) S (C86Z.Physical.init b ε P hor d J κ)) (Pl d)).extra ha
    refine ⟨0, h1, fun γ G s => ward0 (Y := Pl d) (S := S') (v := fun x => rel (T := T) (X := Pl d) (E := E) g x) fun x => ?_⟩
    exact path_zeroS (T := T) (X := Pl d) (E := E) (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ.1 G θ s (C86Z.Physical.turn 1))
      (fun t x => r.read t (FH.C86B.extra (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (κ := κ) ⟨a,θ⟩ x)) _ _ g (fun x => hg _) x
  · push_neg at h
    left
    intro γ G s
    have e := h γ G s (C86Z.Physical.turn 1)
    constructor <;>
    · change pathJ (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ.1 G θ s (C86Z.Physical.turn 1)) _ _ _ _ = 0
      rw [e]; exact path_zero ..

/-- a linear relation of the readouts holds for every function of the potential -/
def Relates (B : ℝ) {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ (T E S : Type) [Fintype T] [Fintype E] [Fintype S] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ B → ∀ g : S → T, (∀ F, ∑ s, r.read (g s) F = 0) →
    ∀ a, ∀ ω ∈ Tz d J, ∀ G (x : Pl d), ZeroSum (rel g x) ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G)

set_option maxHeartbeats 1000000 in
theorem relates {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → Relates B b ε P hor d J c R₀ N := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (FH.W13.Phys.B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (FH.W13.Phys.cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  intro ε b P hor d J _ _ e0 hσ hd h4 N hN he T E S' _ _ _ r ρ τ hp gg hg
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
  let vv : Pl d → S' → Coord T (Pl d) E := fun x => rel gg x
  have iw : InnerLaw (noProf (fam (M := pmC d J P hor) Tt (C86Z.Physical.init b ε P hor d J c.κ)) (Pl d)) vv 0 (resW Tt W) (resW Tt W) := by
    intro Q ω
    exact ward0 (v := vv) fun x => path_zeroS (T := T) (X := Pl d) (E := E) 1 (fun t x => r.read t (C86B.proxy Q.1 J ω.1.1 x)) _ _ gg (fun x => hg _) x
  have key := (stage_law (D := noProf _ (Pl d)) (v := vv) (w := 0)
    (fun Q e X G I _ _ => ae_of_all _ fun ω => by
      change (0 : Pl d → ℂ) + ∑ p ∈ I, (0 : Pl d → ℂ) = 0
      simp)
    (W := resW Tt W) (W' := resW Tt W)
    iw
    (rel_primary Tt r τ gg hg) rd).1
  let p : RQ.Pack _ (keep (pmC d J P hor) Tt) → Prop := fun x' => ∀ a ω G (x : Pl d), ZeroSum (vv x) (x'.2.pot.val a ω G)
  have key1 : p (resS Tt ⟨_,stageJ W (CN.thin c A) R₀ H₀ N⟩) :=
    (stages cov W H₀ (CN.thin c A) R₀ N) ▸ (show p ⟨_,_⟩ from fun a ω G x => (key a ω G).leg x)
  exact FH.W13.Phys.move_thin (W := W) (c := c) A (R₀ := R₀) (H := H₀) (k := N)
    (fun s => ∀ a, ∀ γ ∈ Tt, ∀ G (x : Pl d), ZeroSum (vv x) (s.2.pot.val a γ G))
    (fun a γ hγ G x => key1 a ⟨γ,hγ⟩ G x)
end FH.I1
#print axioms FH.I1.relates
