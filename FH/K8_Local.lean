/-
K8_Local. Local (H8): `FH.V84K.LocalH8` for the actual torus potential, in the localized norm `Wt.loc`, at the
retained histories, from `RQ.EarlierT`. The recursion FH.W13L_Stages is run on the retained model `keep M T` and
carried back (`RQ.stages`). The bound is `B86T.size`, which reads scalar data only: it precedes the probes, and the
threshold precedes the volume, the stage number, the probes and the number of readouts.
-/
import FH.V84K_Need
import FH.RQ_Torus
import FH.C86Q_Book
open MeasureTheory Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K8
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.RiskH FH.RiskH.NP.Part
open FH.W13 (LabReg InReg)
open FH.W13.L (Weights Start Bound Legal Scalars scalars absorb growth Load inv_all)
open FH.W13.L.Phys (LProbes)
open FH.W13.Phys (stage_thin move_thin B0 cW)
open FH.B86A (liftA)
open FH.B86T (Books Book up size size_sum src src_lt src_val)
open RQ (resW resP resF resL resS EarlierT)

section general
variable {M : PM} {α : Type} [Fintype α] [FH.W13.Wt α] {S : Set M.Hist} {F : Fam M 0} {E : M.Ext → Prop}
  {W : InnerJ α M} {H : FamJ α F} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}

theorem weights (h : Cover M 0 S E) {C r : ℝ} (w : Weights C r Ki ok W) :
    Weights (M := keep M S) C r (moves M S Ki) ok (resW S W) := by
  intro b Q t e ha hp hr G hG hi
  obtain ⟨ω,G',he⟩ := hr
  exact RQ.ae_val h.ms (w b Q ⟨t.s1,t.s2,t.sub,t.deep⟩ e ha hp ⟨ω.1,G',he⟩ G hG hi)

theorem start {κ B : ℝ} (s : Start mG ok agree κ B H) :
    Start (M := keep M S) mG ok (agrees M S agree) κ B (resF S H) :=
  ⟨fun a ω => s.proj a ω.1,fun a => RQ.lab_reg (s.reg a),fun a ω => s.legal a ω.1,
    fun a => ⟨(s.bound a).1,(s.bound a).2.mono fun θ hθ t ht ω G =>
      hθ t (fun i => (tr S).mp (ht i)) ω.1 G⟩⟩

theorem books {c : Cst} {C₅ R₀ : ℝ} {D N : ℕ} {h : ℕ → ℝ} (S : Scalars mG Ki ok agree c C₅ R₀ D h F N) :
    Books c R₀ F h N := by
  intro j hj
  have g := FH.B86T.geometry S.hM S.hc S.th S.hok (S.st j hj)
  exact ⟨⟨g.gx,g.mass,g.near,g.diam⟩,fun a => mul_nonneg ((S.st j hj).lab a).1.A0 (Real.exp_pos _).le,
    S.site j hj,S.decay j,FH.R6.Rj1 S.hc S.th.h1 j,S.hc.v⟩

/-- the localized bound of every correction, at the retained histories -/
theorem outputs {c : Cst} {C C₅ R₀ : ℝ} {D N : ℕ} {h : ℕ → ℝ} (v : Cover M 0 S E)
    (s : Scalars (M := keep M S) mG (moves M S Ki) ok (agrees M S agree) c C₅ R₀ D h (fam S F) N) (hC : 1 ≤ C)
    (hB : absorb c (growth (C+8*c.Cv)) ≤ R₀) (hD : 67 ≤ D) (w0 : W.Proj 0) (wr : InReg agree W)
    (hw : ∀ j < N, Weights C (c.Rj R₀ j) Ki ok W) (h0 : Start mG ok agree c.κ (h 0) H) :
    ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ F j).2.lab a) → ∀ ω ∈ S, ∀ G,
      (correctionJ W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) ω G).nm ≤
        c.Rj R₀ j^D * (liftA (h j) ((stage c R₀ F j).2.lab a)).book c.c₀ := by
  intro j hj
  have w0' : (resW S W).Proj 0 := fun Q ω => w0 Q ω.1
  have hw' := fun i hi => weights v (hw i hi)
  have o := (inv_all s hC hB hD w0' (RQ.in_reg wr) hw' (start h0) j hj.le).output s hC hB hD w0' (RQ.in_reg wr) hw' hj (start h0).proj
  let p : RQ.Pack α (keep M S) → Prop := fun x => ∀ a, Elig (2^j) (x.1.2.lab a) → ∀ ω G,
    (correctionJ (resW S W) x.2.pot (x.2.fam.lab a) (c.Rj R₀ j) ω G).nm ≤
      c.Rj R₀ j^D * (liftA (h j) (x.1.2.lab a)).book c.c₀
  have k : p ⟨stage c R₀ (fam S F) j,stageJ (resW S W) c R₀ (resF S H) j⟩ := fun a ha => (o ⟨a,ha⟩).bound
  have k' : p (resS S ⟨stage c R₀ F j,stageJ W c R₀ H j⟩) := (RQ.stages v W H c R₀ j) ▸ k
  intro a ha ω hω G
  have e := RQ.correction v W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) ⟨ω,hω⟩ G
  exact (congrArg FH.W13.Jet.nm e).symm.trans_le (k' a ha ⟨ω,hω⟩ G)
end general

attribute [local instance] FH.W13.Wt.loc

set_option maxHeartbeats 3000000 in
/-- books and localized values, for one probe family; h precedes everything but the constants -/
theorem values {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ,
      ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      Books c R₀ (init b ε P hor d J c.κ) h N ∧
      ∀ (U T E : Type) [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ)
        (τ : ℝ → (Ysy b ε hor d).V → E → ℂ), LProbes b ε hor d J r ρ τ B →
        ∀ a, ∀ ω ∈ NP.General.chosen 0 d J, ∀ G,
          ((FH.W13.Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G).nm ≤ size c R₀ (init b ε P hor d J c.κ) h N a := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,HH⟩ := scalars hc' 67 (B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := HH R₀ ((le_max_left _ _).trans hR)
  refine ⟨h,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 N hN he
  have v := he 0 hN
  have cov := NP.General.cover 0 d J P hor
  have S := HS (M := keep (pmC d J P hor) (NP.General.chosen 0 d J)) (mGB d J) (moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (fam _ (init b ε P hor d J c.κ)) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  refine ⟨RQ.books_thin A (RQ.books_keep cov (books S)),?_⟩
  intro U T E _ _ _ _ r ρ τ hp a ω hω G
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => FH.W13.L.Phys.weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu)
      (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have st := FH.W13.L.Phys.start (P := P) (J := J) hD e0 hd h4 (FH.B86S.slack_ok hc).1 hp
  rw [← h0] at st
  have o := outputs cov S (le_max_left _ _) ((le_max_right R₁ _).trans hR) le_rfl
    (inside_proj P hor d J r ρ) (FH.W13.Phys.in_reg (P := P) hp.full) hw st
  have o' : ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a) →
      ∀ ω ∈ NP.General.chosen 0 d J, ∀ G, (correctionJ (inside P hor d J r ρ 0)
        (stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).pot
        ((stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).fam.lab a) (c.Rj R₀ j) ω G).nm ≤
        c.Rj R₀ j^67 * (liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)).book c.c₀ :=
    fun j hj => move_thin (W := inside P hor d J r ρ 0) (c := c) A (R₀ := R₀) (H := primaryJ b ε P hor d J c.κ r τ 0) (k := j) (fun s =>
      ∀ a, Elig (2^j) (s.1.2.lab a) →
        ∀ ω ∈ NP.General.chosen 0 d J, ∀ G, (correctionJ (inside P hor d J r ρ 0) s.2.pot (s.2.fam.lab a) (c.Rj R₀ j) ω G).nm ≤
          c.Rj R₀ j^67 * (liftA (h j) (s.1.2.lab a)).book c.c₀) (o j hj)
  have e := src_val (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) (c := c) (R₀ := R₀) (N := N) a ω G
  refine (congrArg FH.W13.Jet.nm e).trans_le ?_
  exact o' _ (src_lt a) _ (src c R₀ _ N a).2.2 ω hω G

theorem size_nonneg {M : PM} {F : Fam M 0} {c : Cst} {R₀ : ℝ} {h : ℕ → ℝ} {N : ℕ} (B : Books c R₀ F h N)
    (a : (stage c R₀ F N).1.ι) : 0 ≤ size c R₀ F h N a := by
  have k := B _ (src_lt a)
  exact mul_nonneg (pow_nonneg (zero_le_one.trans k.r1) _) (mul_nonneg (k.pos _) (Real.exp_pos _).le)

/-- **local (H8)**, every stage number, N = 0 included, with a nonnegative bound -/
theorem ldom {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, EarlierT b ε P hor d J c R₀ A N → ∃ f, (∀ a, 0 ≤ f a) ∧ FH.V84K.LDom b ε P hor d J c R₀ N B f := by
  obtain ⟨R₁,h1,H⟩ := values hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR => ?_⟩
  obtain ⟨h,HS⟩ := H R₀ hR
  intro ε b P hor d J _ _ e0 hσ hd h4 N he
  rcases N.eq_zero_or_pos with rfl | hN
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun r ρ τ _ a => Empty.elim a,fun k i z S hL hS => ?_⟩
    have B0 : Books c R₀ (init b ε P hor d J c.κ) h 0 := fun j hj => absurd hj (Nat.not_lt_zero _)
    refine le_trans (le_of_eq ?_) (size_sum hc B0 k i z S hL hS)
    exact Finset.sum_congr rfl fun a _ => Empty.elim a
  · obtain ⟨bk,vl⟩ := HS ε b P hor d J e0 hσ hd h4 N hN he
    exact ⟨size c R₀ (init b ε P hor d J c.κ) h N,size_nonneg bk,fun r ρ τ hp => vl _ _ _ r ρ τ hp,
      fun k i z S hL hS => size_sum hc bk k i z S hL hS⟩

/-- **`FH.V84K.LocalH8`** -/
theorem local_h8 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, EarlierT b ε P hor d J c R₀ A N → FH.V84K.LocalH8 b ε P hor d J c R₀ N B := by
  obtain ⟨R₁,h1,H⟩ := ldom hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N he => ?_⟩
  obtain ⟨f,-,hf⟩ := H R₀ hR ε b P hor d J e0 hσ hd h4 N he
  exact ⟨f,hf⟩
end FH.K8
#print axioms FH.K8.values
#print axioms FH.K8.ldom
#print axioms FH.K8.local_h8
