/-
FH.W13L_StagesT. The one-label estimates in the localized norm on the RETAINED histories, from `RQ.EarlierT` (the
restricted bridge): the port of `W13L_Torus.stages`. For EVERY stage j ≤ N: `TopT` at j; for every j < N: the corrections.
The recursion is run on the model `keep M T`; `RQ.stages` identifies its jets with the restrictions of the full ones.
-/
import FH.W13L_RestT
import FH.RQ_Region
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ newPotJ stageJ stepJ correctionJ)
open FH.B86A (liftA lifted fee need)
open FH.RiskH.NP.Part (keep pot fam lab agrees Cover moves tr)
open RQ (resW resP resL resF resS Pack)

section abstract_
variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ C : ℝ} {S : Set M.Hist} {Ex : M.Ext → Prop}
  {F : Fam M 0} {W : InnerJ α M} {H : FamJ α F} {h : ℕ → ℝ} {N D : ℕ}

theorem weights_keep (v : Cover M 0 S Ex) {C r : ℝ} (w : Weights C r Ki ok W) :
    Weights (M := keep M S) C r (moves M S Ki) ok (resW S W) := by
  intro b Q t e ha hp hr G hG hi
  obtain ⟨ω,G',he⟩ := hr
  exact RQ.ae_val v.ms (w b Q ⟨t.s1,t.s2,t.sub,t.deep⟩ e ha hp ⟨ω.1,G',he⟩ G hG hi)

theorem start_keep {κ B : ℝ} (s : Start mG ok agree κ B H) :
    Start (M := keep M S) mG ok (agrees M S agree) κ B (resF S H) :=
  ⟨fun a ω => s.proj a ω.1,fun a => RQ.lab_reg (s.reg a),fun a ω => s.legal a ω.1,
    fun a => ⟨(s.bound a).1,(s.bound a).2.mono fun θ hθ t ht ω G =>
      hθ t (fun i => (tr S).mp (ht i)) ω.1 G⟩⟩

/-- what is known of one state on the retained histories -/
structure OnS (S : Set M.Hist) (ok : Finset M.Cell → ML M → Prop) (κ b h : ℝ) (x : Pack α M) : Prop where
  pot : ∀ ω ∈ S, ∀ G, (x.2.pot.on Finset.univ ω G).nm ≤ (Finset.univ : Finset M.Cell).card * b
  bound : ∀ a, 0 ≤ (liftA h (x.1.2.lab a)).A ∧ ∀ᵐ θ ∂(x.1.2.lab a).π₀, ∀ s : (x.1.2.lab a).Smp,
    (∀ i, TCl ((x.1.2.lab a).x i) ((x.1.2.lab a).r i) (s i)) → ∀ ω ∈ S, ∀ G, ((x.2.fam.lab a).val ω G θ s).nm ≤
      (liftA h (x.1.2.lab a)).A * Real.exp (-((κ-1/2)*M.kE ((x.1.2.lab a).marks θ))) * (x.1.2.lab a).ind ω G s
  legal : ∀ a, ∀ ω ∈ S, ∀ G θ s, (x.2.fam.lab a).val ω G θ s ≠ 0 →
    ok (x.1.2.lab a).S ((x.1.2.lab a).marks θ) ∧ MSep M ((x.1.2.lab a).marks θ) (x.1.2.lab a).x (x.1.2.lab a).r

/-- the corresponding statement on the retained model -/
structure In' (ok : Finset M.Cell → ML M → Prop) (κ b h : ℝ) (x : Pack α (keep M S)) : Prop where
  site : Site x.2.pot b
  bound : ∀ a, Bound κ (liftA h (x.1.2.lab a)).A (x.2.fam.lab a)
  legal : ∀ a, Legal (M := keep M S) ok (x.2.fam.lab a)

theorem In'.on {κ b h : ℝ} {x : Pack α M} (i : In' (S := S) ok κ b h (resS S x)) : OnS S ok κ b h x := by
  refine ⟨fun ω hω G => (i.site.on Finset.univ ⟨ω,hω⟩ G).1,fun a => ⟨(i.bound a).1,(i.bound a).2.mono fun θ hθ s hs ω hω G => ?_⟩,
    fun a ω hω G θ s => i.legal a ⟨ω,hω⟩ G θ s⟩
  exact hθ s (fun k => (tr S).mpr (hs k)) ⟨ω,hω⟩ G

theorem onS_all (v : Cover M 0 S Ex)
    (s : Scalars (M := keep M S) mG (moves M S Ki) ok (agrees M S agree) c C₅ R₀ D h (fam S F) N) (hC : 1 ≤ C)
    (hB : absorb c (growth (C+8*c.Cv)) ≤ R₀) (hD : 67 ≤ D) (w0 : W.Proj 0) (wr : InReg agree W)
    (hw : ∀ j < N, Weights C (c.Rj R₀ j) Ki ok W) (h0 : Start mG ok agree c.κ (h 0) H) :
    (∀ j ≤ N, OnS S ok c.κ (∑ i ∈ Finset.range j, siteV c R₀ D i (h i)) (h j) ⟨stage c R₀ F j,stageJ W c R₀ H j⟩) ∧
    ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ F j).2.lab a) → ∀ ω ∈ S, ∀ G,
      (correctionJ W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) ω G).nm ≤
        c.Rj R₀ j^D * (liftA (h j) ((stage c R₀ F j).2.lab a)).book c.c₀ := by
  have w0' : (resW S W).Proj 0 := fun Q ω => w0 Q ω.1
  have hw' := fun i hi => weights_keep v (hw i hi)
  have iv := inv_all s hC hB hD w0' (RQ.in_reg wr) hw' (start_keep h0)
  constructor
  · intro j hj
    have k : In' (S := S) ok c.κ (∑ i ∈ Finset.range j, siteV c R₀ D i (h i)) (h j)
        (⟨stage c R₀ (fam S F) j,stageJ (resW S W) c R₀ (resF S H) j⟩ : Pack α (keep M S)) :=
      ⟨(iv j hj).site,(iv j hj).bound,(iv j hj).legal⟩
    rw [RQ.stages v W H c R₀ j] at k
    exact k.on
  · intro j hj
    have o := (iv j hj.le).output s hC hB hD w0' (RQ.in_reg wr) hw' hj (start_keep h0).proj
    let p : Pack α (keep M S) → Prop := fun x => ∀ a, Elig (2^j) (x.1.2.lab a) →
      ∀ ω G, (correctionJ (resW S W) x.2.pot (x.2.fam.lab a) (c.Rj R₀ j) ω G).nm ≤ c.Rj R₀ j^D * (liftA (h j) (x.1.2.lab a)).book c.c₀
    have k : p ⟨stage c R₀ (fam S F) j,stageJ (resW S W) c R₀ (resF S H) j⟩ := fun a ha => (o ⟨a,ha⟩).bound
    have k' : p (resS S ⟨stage c R₀ F j,stageJ W c R₀ H j⟩) := (RQ.stages v W H c R₀ j) ▸ k
    intro a ha ω hω G
    have e := RQ.correction v W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) (c.Rj R₀ j) ⟨ω,hω⟩ G
    exact (congrArg Jet.nm e).symm.trans_le (k' a ha ⟨ω,hω⟩ G)
end abstract_

namespace Phys
open FH.PA FH.HI FH.AR
open FH.C86Z.Physical FH.W13.Phys
open FH.C86Z (Coord)
open FH.RiskH.NP.General (chosen good)
attribute [local instance] Wt.loc

/-- **the localized recursion on the retained histories**, all stages up to N -/
structure OutL {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (c : Cst) (A R₀ : ℝ) (r : FH.C86Z.Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h : ℕ → ℝ) (N : ℕ) : Prop where
  at_ : ∀ j ≤ N, TopT b ε P hor d J c A R₀ r ρ τ h j
  corr : ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a) → ∀ γ ∈ chosen 0 d J, ∀ G,
    (correctionJ (inside P hor d J r ρ 0) (Interface.potN b ε P hor d J c R₀ r ρ τ j)
      ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a) (c.Rj R₀ j) γ G).nm ≤
    c.Rj R₀ j ^ 67 * (liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)).book c.c₀

set_option maxHeartbeats 3000000 in
theorem stagesT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, h 0 = B0 B ∧
      ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (U T E : Type) [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (r : FH.C86Z.Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      LProbes b ε hor d J r ρ τ B → ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N →
      OutL b ε P hor d J c A R₀ r ρ τ h N := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (FH.W13.Phys.cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  refine ⟨h,h0,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 U T E _ _ _ _ r ρ τ hp N hN he
  have v := he 0 hN
  have cov := FH.RiskH.NP.General.cover 0 d J P hor
  have S := HS (M := keep (pmC d J P hor) (chosen 0 d J)) (mGB d J) (FH.RiskH.NP.Part.moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (fam _ (init b ε P hor d J c.κ)) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu)
      (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have st := start (P := P) (J := J) hD e0 hd h4 (FH.B86S.slack_ok hc).1 hp
  rw [← h0] at st
  obtain ⟨o1,o2⟩ := onS_all cov S (le_max_left _ _) ((le_max_right R₁ _).trans hR) le_rfl
    (inside_proj P hor d J r ρ) (in_reg (P := P) hp.full) hw st
  have ok' : OkC (M := pmC d J P hor) (okF b ε P hor d J c) := ⟨v.hk.empty,v.hk.mono,v.hk.union⟩
  refine ⟨fun j hj => ?_,fun j hj => ?_⟩
  · have k := move_thin (W := inside P hor d J r ρ 0) (c := c) A (R₀ := R₀) (H := primaryJ b ε P hor d J c.κ r τ 0) (k := j)
      (fun s => OnS (chosen 0 d J) (okF b ε P hor d J c) c.κ (∑ i ∈ Finset.range j, siteV (CN.thin c A) R₀ 67 i (h i)) (h j) s) (o1 j hj)
    refine ⟨⟨_,S.hM,S.th⟩,ok',S.decay j,fun γ hγ G => ?_,k.bound,k.legal⟩
    refine (k.pot γ hγ G).trans ((mul_le_mul_of_nonneg_left (S.small j) (Nat.cast_nonneg _)).trans (le_of_eq ?_))
    rw [mul_one, Finset.card_univ]; rfl
  · exact move_thin (W := inside P hor d J r ρ 0) (c := c) A (R₀ := R₀) (H := primaryJ b ε P hor d J c.κ r τ 0) (k := j) (fun s =>
      ∀ a, Elig (2^j) (s.1.2.lab a) → ∀ ω ∈ chosen 0 d J, ∀ G,
        (correctionJ (inside P hor d J r ρ 0) s.2.pot (s.2.fam.lab a) (c.Rj R₀ j) ω G).nm ≤
          c.Rj R₀ j^67 * (liftA (h j) (s.1.2.lab a)).book c.c₀) (o2 j hj)
#print axioms stagesT
end Phys
end FH.W13.L
