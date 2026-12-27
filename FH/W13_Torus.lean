/-
FH.W13_Torus. The one-label estimates for the actual torus model: `Scalars`, the invariant at every stage, the output at
every eligible label, and `Interface.Moments`. Input: the zero-rate scalar stages (`Earlier`), a normalized probe
family, and `3 σ ≤ 1`. The threshold and the allowances are chosen before the volume, the stage number and the probes.
-/
import FH.W13_StartReg
import FH.W13_Scalars
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical

section thin
variable {α : Type} [Fintype α] {M : PM} {F : Fam M 0}

/-- scalar and jet state of a stage together -/
def pack (W : InnerJ α M) (c : Cst) (R₀ : ℝ) (H : FamJ α F) (k : ℕ) : Σ s : Pot M × Fam M 0, StateJ α s :=
  ⟨stage c R₀ F k,stageJ W c R₀ H k⟩

/-- the lower price and the width of the proof disc do not enter the stages -/
theorem pack_thin (W : InnerJ α M) (c : Cst) (A R₀ : ℝ) (H : FamJ α F) (k : ℕ) :
    pack W (CN.thin c A) R₀ H k = pack W c R₀ H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun q : Σ s : Pot M × Fam M 0, StateJ α s =>
      (⟨(q.1.1.add (Vpot q.1.1 q.1.2 (c.Rj R₀ k) (2^k) k), newFam q.1.1 q.1.2 (c.Rj R₀ k) (2^k) k c.c₀ (c.eps R₀ k)),
        stepJ W q.2.pot q.2.fam (c.Rj R₀ k) (2^k) k c.c₀ (c.eps R₀ k)⟩ : Σ s : Pot M × Fam M 0, StateJ α s)) ih

theorem move_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {k : ℕ}
    (m : (Σ s : Pot M × Fam M 0, StateJ α s) → Prop) (h : m (pack W (CN.thin c A) R₀ H k)) : m (pack W c R₀ H k) :=
  pack_thin W c A R₀ H k ▸ h

theorem stage_thin (c : Cst) (A R₀ : ℝ) (F : Fam M 0) (k : ℕ) : stage (CN.thin c A) R₀ F k = stage c R₀ F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun q : Pot M × Fam M 0 =>
      (q.1.add (Vpot q.1 q.2 (c.Rj R₀ k) (2^k) k), newFam q.1 q.2 (c.Rj R₀ k) (2^k) k c.c₀ (c.eps R₀ k))) ih
theorem inv_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {mG : MeasurableSpace (ML M)}
    {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {D : ℕ} {h : ℕ → ℝ} {j : ℕ}
    (i : Inv mG ok agree (CN.thin c A) R₀ D h W H j) : Inv mG ok agree c R₀ D h W H j := by
  have e := pack_thin W c A R₀ H j
  have k : ∀ q : (Σ s : Pot M × Fam M 0, StateJ α s), pack W (CN.thin c A) R₀ H j = q →
      PotReg mG agree q.2.pot ∧ Site q.2.pot (∑ i ∈ Finset.range j, siteV c R₀ D i (h i)) ∧
      (∀ a, LabReg mG agree (q.2.fam.lab a)) ∧ (∀ a, Legal ok (q.2.fam.lab a)) ∧
      ∀ a, Bound c.κ (FH.B86A.liftA (h j) (q.1.2.lab a)).A (q.2.fam.lab a) := by
    rintro q rfl
    exact ⟨i.pr,i.site,i.reg,i.legal,i.bound⟩
  obtain ⟨a,b,c,d,e⟩ := k _ e
  exact ⟨a,b,c,d,e⟩

theorem out_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {D : ℕ} {s : ℝ} {j : ℕ}
    (o : ∀ a : {a // Elig (2^j) ((stage (CN.thin c A) R₀ F j).2.lab a)},
      LabelOutput (c.Rj R₀ j) c.c₀ s D W (stageJ W (CN.thin c A) R₀ H j).pot ((stageJ W (CN.thin c A) R₀ H j).fam.lab a.1)) :
    ∀ a : {a // Elig (2^j) ((stage c R₀ F j).2.lab a)},
      LabelOutput (c.Rj R₀ j) c.c₀ s D W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a.1) := by
  have k : ∀ q : (Σ s : Pot M × Fam M 0, StateJ α s), pack W (CN.thin c A) R₀ H j = q →
      ∀ a : {a // Elig (2^j) (q.1.2.lab a)}, LabelOutput (c.Rj R₀ j) c.c₀ s D W q.2.pot (q.2.fam.lab a.1) := by
    rintro q rfl
    exact o
  exact k _ (pack_thin W c A R₀ H j)

theorem mom_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {N : ℕ}
    (o : PrefixMoments W (CN.thin c A) R₀ H N) : PrefixMoments W c R₀ H N := by
  intro j hj
  have k : ∀ q : (Σ s : Pot M × Fam M 0, StateJ α s), pack W (CN.thin c A) R₀ H j = q →
      StepMoments W q.2.pot q.2.fam (c.Rj R₀ j) (2^j) := by
    rintro q rfl
    exact o j hj
  exact k _ (pack_thin W c A R₀ H j)
end thin

/-- everything the recursion gives at one point; the power is 67 -/
structure Output {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {T E : Type} [Fintype T] [Fintype E] (c : Cst) (A R₀ : ℝ) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h : ℕ → ℝ) (N : ℕ) : Prop where
  scal : ∃ C₅, Scalars (M := pmC d J P hor) (mGB d J) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) agB (CN.thin c A) C₅ R₀ 67 h
    (init b ε P hor d J c.κ) N
  inv : ∀ j ≤ N, Inv (M := pmC d J P hor) (mGB d J) (Spn (famC (F0B b ε P hor d J c.κ 0))) agB c R₀ 67 h
    (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) j
  out : ∀ j < N, ∀ a : {a // Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)},
    LabelOutput (c.Rj R₀ j) c.c₀ (h j) 67 (inside P hor d J r ρ 0) (torus b ε P hor d J c.κ r ρ τ c R₀ j 0).pot
      ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a.1)
  moments : PrefixMoments (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) N

set_option maxHeartbeats 3000000 in
/-- **The one-label estimates for the actual model.** -/
theorem stages {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, h 0 = B0 B ∧
      ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, 0 < N → FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      Output b ε P hor d J c A R₀ r ρ τ h N := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  refine ⟨h,h0,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N hN he
  have v := he 0 hN
  have S := HS (mGB d J) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) agB (init b ε P hor d J c.κ) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu) (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have hk : 1/2 ≤ c.κ := (FH.B86S.slack_ok hc).1
  have st := start (P := P) (J := J) hD e0 hd h4 hk hp
  rw [← h0] at st
  have hC : 1 ≤ C := le_max_left _ _
  have hB := (le_max_right R₁ _).trans hR
  have wr := in_reg (P := P) hp
  have w0 := inside_proj P hor d J r ρ
  have iv := inv_all S hC hB le_rfl w0 wr hw st
  exact ⟨⟨_,S⟩,fun j hj => inv_thin A (iv j hj),
    fun j hj => out_thin A (fun a => (iv j hj.le).output S hC hB le_rfl w0 wr hw hj st.proj a),
    mom_thin A (moments_all S hC hB le_rfl w0 wr hw st)⟩

/-- **`Interface.Moments` for the actual model**, the volume and the probe family arbitrary -/
theorem moments {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      Interface.Moments b ε P hor d J c R₀ r ρ τ N := by
  obtain ⟨R₁,h1,H⟩ := stages hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N he => ?_⟩
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    exact fun j hj => absurd hj (Nat.not_lt_zero j)
  · obtain ⟨h',_,h2⟩ := H R₀ hR
    exact (h2 ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N h he).moments

#print axioms stages
#print axioms moments
end FH.W13.Phys
