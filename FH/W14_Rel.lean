/-
FH.W14_Rel. One stage of the recursion on holomorphic functions and on jets (part 1: potentials, ratios, corrections).
`M` is any path model whose field `y` carries the strengths of four probes; `σ` is a linear change of the strengths
(scaling and phases); `Tj x r (fun z => .. (σ z)) A` says that A is the jet, on the coordinates x, of the function.
Everything is qualitative at one radius r with σ (Bl r) in the disc of the stage.
-/
import FH.W14_Jet
import FH.C86Z_Stages
import FH.CN_PC5
import FH.CN_PFin
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Rel
open Classical FH FH.C FH.PB FH.R6 FH.C86Z FH.W13
open FH.R5 (TC TCl Ok5)
open FH.R6.CN (LCrS LokS StartS ThU)
open FHG (er)

variable {α : Type} [Fintype α] (x : Fin 4 → α) (r : ℝ) (σ : Fld → Fld)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ} {j : ℕ} {U : Pot M} {F : Fam M 0} {L : Label M 0}

def RW (W : InnerJ α M) : Prop := ∀ Q ω, Tj x r (fun z => M.wi Q (σ z) ω) (W.wi Q ω)
def RP (P : PotJ α U) : Prop := ∀ a ω G, Tj x r (fun z => U.val a ω G (σ z)) (P.val a ω G)
def RL (K : LabelJ α L) : Prop := ∃ gd : L.Θ₀ → Prop, (∀ᵐ θ ∂L.π₀, gd θ) ∧ ∀ θ, gd θ → ∀ s : L.Smp,
  (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, Tj x r (fun z => L.f ω G θ s (σ z)) (K.val ω G θ s)
def RF (H : FamJ α F) : Prop := ∀ a, RL x r σ (H.lab a)

variable {x r σ}
theorem RP.zero : RP x r σ (PotJ.zero (α := α) M) := fun a => a.elim
theorem RP.add {V : Pot M} {P : PotJ α U} {Q : PotJ α V} (h : RP x r σ P) (k : RP x r σ Q) : RP x r σ (P.add Q) := by
  rintro (a | a); exacts [h a, k a]

/-- a dominated integral, the bound for almost every point and every field -/
theorem jint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Fld → ℂ} {b : Ω → ℝ} {J : Ω → Jet α} (h0 : 0 < r)
    (hd : ∀ᵐ ω ∂μ, Tj x r (f ω) (J ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => f ω y) μ)
    (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Bl r, ‖f ω y‖ ≤ b ω) (hi : Integrable b μ) : Tj x r (fun y => ∫ ω, f ω y ∂μ) (intJ μ J) := (Tj.int h0 hd hm hb hi).1

section stage
variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F)
  (h0 : 0 < r) (hσ : ∀ z ∈ Bl r, ‖σ z‖ < c.del R₀ (j + 1))
  {W : InnerJ α M} {P : PotJ α U} {H : FamJ α F} {K : LabelJ α L} (hW : RW x r σ W) (hP : RP x r σ P)

include hc th st h0 hσ hP in
theorem on_rel (X : Finset M.Cell) (ω : M.Hist) (G : ML M) : Tj x r (fun z => U.on X (σ z) ω G) (P.on X ω G) := by
  obtain ⟨b, b0, b1, b2, b3⟩ := maj hc th.h1 st.c17 (fun a => (st.pot a).1) X (fun _ => 1) fun _ => zero_le_one
  refine (Tj.tsum (b := b) h0 (fun a => ?_) (fun a y hy => ?_) b2).1
  · unfold PotJ.read; by_cases h : Disjoint (U.sup a) X
    · simp only [if_pos h]; exact Tj.zero h0
    · simp only [if_neg h]; exact hP a ω G
  · dsimp only; split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      have g := (st.pot a).1
      rw [h4, one_mul]; exact toR h3 ((hσ y hy).le.trans (del_mon hc th.h1 (by omega))) _ _

variable {b₀ : M.Pt} {Q : M.Cb} (hQ : TC M b₀ (c.Rj R₀ j) Q)
/-- the constant in front of `exp K_o` -/
def B0 (c : Cst) (R₀ : ℝ) (j : ℕ) : ℝ := Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3) * Real.exp (1 / 3)

include hM hc th st hQ in
theorem in_bd {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) (G : ML M) :
    ‖M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G)‖ ≤ B0 c R₀ j * Real.exp (Ki Q ω) := by
  obtain ⟨n1, n2, n3⟩ := CN.nums hc th hy
  have k0 : (0:ℝ) ≤ Ki Q ω := Nat.cast_nonneg _
  have t0 := CN.tt0 (C₅ := C₅) y
  have csh0 : 0 ≤ Csh c := by have := hc.pos.1; have := hc.pos.2.1; have := hc.v; unfold Csh; linarith
  have R0 := Rj0 hc th.h1 j
  have h := CN.wt_norm hM hc th st hQ hy ω G
  have h' : er ‖M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G)‖ ≤ er (B0 c R₀ j * Real.exp (Ki Q ω)) := by
    refine h.trans ?_
    calc _ ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * er (Real.exp (Ki Q ω)) * er (Real.exp (1 / 3)) := by
          gcongr
          · exact CN.E0_le hM hc th st hQ ω _
          · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
          · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans (le_add_of_nonneg_left (by positivity)) n3))
      _ = _ := by
          unfold B0
          rw [CN.ofR_mul (by positivity), CN.ofR_mul (by positivity)]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold B0; positivity)).1 h'

include hc th st h0 hσ hW hP in
theorem inside_rel (Q : M.Cb) (ω : M.Hist) (G : ML M) :
    Tj x r (fun z => M.wi Q (σ z) ω * Complex.exp (U.on (M.cells Q) (σ z) ω G)) (insideJ W P Q G ω) :=
  (hW Q ω).mul h0 ((on_rel hc th st h0 hσ hP _ ω G).expZ h0)

variable {e : M.Ext} (ha : M.adm 0 Q e) (hp : M.plain Q e)
include hM hc th st hQ ha hp in
theorem iK (G : ML M) (oG : G = ∅ ∨ ok (M.cells Q) G) (m1 : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) :
    Integrable (fun ω => Real.exp (Ki Q ω : ℝ)) (M.ker 0 Q G e) ∧ ∫ ω, Real.exp (Ki Q ω : ℝ) ∂M.ker 0 Q G e ≤ (KK c 0 Q e).toReal := by
  have m : Measurable fun ω => Real.exp (Ki Q ω : ℝ) := Real.measurable_exp.comp (CN.Km hM)
  have l := CN.intK hM hc th st hQ ha hp G oG m1
  have t := CN.KKtop hM hc th st hQ ha hp
  refine ⟨⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 (l.trans_lt (lt_top_iff_ne_top.2 t))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) m.aestronglyMeasurable]
  exact ENNReal.toReal_mono t l

include hM hc th st h0 hσ hW hP hQ ha hp in
theorem den_rel : Tj x r (fun z => Dint (g := 0) U (σ z) Q e) (denJ W P Q e) :=
  jint (b := fun ω => B0 c R₀ j * Real.exp (Ki Q ω)) h0 (ae_of_all _ fun ω => inside_rel hc th st h0 hσ hW hP Q ω ∅)
    (fun y hy => (CN.wum hM st (σ y) ∅).aestronglyMeasurable) (ae_of_all _ fun ω y hy => in_bd hM hc th st hQ (hσ y hy).le ω ∅)
    ((iK hM hc th st hQ ha hp ∅ (.inl rfl) fun z hz => absurd hz (Finset.notMem_empty z)).1.const_mul _)

/-! ### numerators -/
variable (hL : Ok5 mG agree c.κ (c.del R₀ j) L) (hK : RL x r σ K)
include hc in
theorem kap0 : 0 ≤ c.κ := by have := hc.k; have := le_max_right c.Ccl 0; linarith

include hc hL in
/-- the coefficient is at most A -/
theorem f_bd {gd : L.Θ₀ → Prop} (h3 : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G y, ‖y‖ ≤ c.del R₀ j →
      ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ))) * L.ind ω G s)
    {θ : L.Θ₀} (hθ : gd θ) {s : L.Smp} (hs : ∀ i, TCl (L.x i) (L.r i) (s i)) (ω : M.Hist) (G : ML M) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) :
    ‖L.f ω G θ s y‖ ≤ L.A := by
  refine (h3 θ hθ s hs ω G y hy).trans ?_
  have a : Real.exp (-(c.κ * M.kE (L.marks θ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (kap0 hc) (Nat.cast_nonneg _)))
  have b := ind01 L ω G s
  calc _ ≤ L.A * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left a hL.A0) b.2 b.1 (by have := hL.A0; linarith)
    _ = L.A := by ring

variable (hS : L.S ⊆ M.B b₀ (c.Rj R₀ j / 20)) (hlk : LokS ok L) {n : ℕ} {q : Tr M n} {i : Fin n} (hq : TC M b₀ (c.Rj R₀ j) (q.2 i))
  (ha' : M.adm 0 (q.2 i) e) (hp' : M.plain (q.2 i) e)

include hM hc th hk st h0 hσ hW hP hL hK hS hlk hq ha' hp' in
theorem num_rel : Tj x r (fun z => Nint U L (σ z) q i e) (numJ W P K q i e) := by
  obtain ⟨gd, h1, h2, h3⟩ := hL.gd
  obtain ⟨gk, k1, k2⟩ := hK
  haveI := pi_prob hL
  have dj := del_mon hc th.h1 (Nat.le_succ j)
  have A0 := hL.A0
  have B1 : 0 ≤ B0 c R₀ j := by unfold B0; positivity
  have h3' : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G y, ‖y‖ ≤ c.del R₀ j →
      ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ))) * L.ind ω G s := fun θ h s hs => (h3 θ h s hs).2.1
  have good : ∀ᵐ θ ∂L.π, Gd L (fun t => gd t ∧ gk t) θ := Gd_ae hL (h1.and k1)
  have bd : ∀ θ, Gd L (fun t => gd t ∧ gk t) θ → ∀ y ∈ Bl r, ∀ ω, ‖NI U L (σ y) q i θ ω‖ ≤ B0 c R₀ j * L.A * Real.exp (Ki (q.2 i) ω) := fun θ hθ y hy ω => by
    have hy' := (hσ y hy).le
    have a1 := in_bd hM hc th st hq hy' ω (L.marks θ.1)
    have a2 := f_bd hc hL h3' hθ.1.1 hθ.2 ω (L.marks θ.1) (hy'.trans dj)
    have a3 := prodI (g := 0) n q i ω (L.marks θ.1)
    unfold NI; rw [norm_mul, norm_mul]
    calc _ ≤ B0 c R₀ j * Real.exp (Ki (q.2 i) ω) * L.A * 1 := mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) a3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have mk1 : ∀ θ : L.Θ, ∀ z ∈ L.marks θ.1, M.mcell z ∈ M.cells (q.2 i) ∧ M.side (q.2 i) / 6 ≤ M.depth (q.2 i) (M.mcell z) :=
    fun θ z hz => hq.deep _ (hS (hL.inside θ.1 z hz))
  have sub : L.S ⊆ M.cells (q.2 i) := fun z hz => (hq.deep z (hS hz)).1
  have zz : ∀ θ : L.Θ, (∀ ω y, NI U L y q i θ ω = 0) ∨ ok (M.cells (q.2 i)) (L.marks θ.1) := fun θ => by
    by_cases hz : ∃ ω y', L.f ω (L.marks θ.1) θ.1 θ.2 y' ≠ 0
    · obtain ⟨ω', y', hz⟩ := hz; exact .inr (hk.mono _ _ _ sub (hlk.1 _ _ _ _ _ hz))
    · push_neg at hz; exact .inl fun ω y => by unfold NI; rw [hz ω y]; simp
  have rel : ∀ θ, Gd L (fun t => gd t ∧ gk t) θ → ∀ ω, Tj x r (fun z => NI U L (σ z) q i θ ω) (markedJ W P K q i θ ω) := fun θ hθ ω =>
    ((inside_rel hc th st h0 hσ hW hP (q.2 i) ω (L.marks θ.1)).mul h0 (k2 θ.1 hθ.1.2 θ.2 hθ.2 ω _)).mul h0 (Tj.const h0 _)
  have NIeq : ∀ y h, (∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, L.f ω G θ s y = h ((ω, G), (θ, s))) →
      ∀ θ, gd θ.1 → (∀ i, TCl (L.x i) (L.r i) (θ.2 i)) → NI U L y q i θ = NIh U L h y q i θ := fun y h eh θ hθ ht => by
    funext ω; unfold NI NIh; rw [eh θ.1 hθ θ.2 ht]
  refine jint (f := fun θ z => ∫ ω, NI U L (σ z) q i θ ω ∂M.ker 0 (q.2 i) (L.marks θ.1) e) (b := fun _ => B0 c R₀ j * L.A * (KK c 0 (q.2 i) e).toReal) h0
    (good.mono fun θ hθ => ?_) (fun y hy => ?_) (good.mono fun θ hθ y hy => ?_) (integrable_const _)
  · rcases zz θ with z0 | oG
    · have e1 : ∀ ω, ∀ s, markedJ W P K q i θ ω (mask x s) = 0 := fun ω s => by
        have a := rel θ hθ ω
        simp only [z0] at a
        exact (a.cf s).symm.trans ((Tj.zero (x := x) (α := α) h0).cf s)
      refine ⟨by simp only [z0]; exact hol_const _, fun s => ?_⟩
      simp only [z0]
      have : innerNumJ W P K q i e θ (mask x s) = 0 := by
        show ∫ ω, markedJ W P K q i θ ω (mask x s) ∂_ = 0
        simp only [e1, integral_zero]
      rw [this, integral_zero]; exact (Tj.zero (x := x) (α := α) h0).cf s
    · refine jint (b := fun ω => B0 c R₀ j * L.A * Real.exp (Ki (q.2 i) ω)) h0 (ae_of_all _ (rel θ hθ)) (fun y hy => ?_) (ae_of_all _ fun ω y hy => bd θ hθ y hy ω)
        ((iK hM hc th st hq ha' hp' _ (.inr oG) (mk1 θ)).1.const_mul _)
      obtain ⟨h, mh, eh⟩ := h2 (σ y)
      rw [NIeq _ h eh θ hθ.1.1 hθ.2]
      exact ((NIm hM st.pot hL mh (σ y) i).comp ((measurable_const (a := ((q, e), θ))).prodMk (measurable_id (α := M.Hist)))).aestronglyMeasurable
  · obtain ⟨h, mh, eh⟩ := h2 (σ y)
    have m := (NIm2 hM st.pot hL mh (σ y) i).comp ((measurable_const (a := (q, e))).prodMk (measurable_id (α := L.Θ)))
    exact m.aestronglyMeasurable.congr (good.mono fun θ hθ => by
      show ∫ ω, NIh U L h (σ y) q i θ ω ∂_ = ∫ ω, NI U L (σ y) q i θ ω ∂_; rw [NIeq _ h eh θ hθ.1.1 hθ.2]; rfl)
  · rcases zz θ with z0 | oG
    · simp only [z0, integral_zero, norm_zero]; exact mul_nonneg (mul_nonneg B1 A0) ENNReal.toReal_nonneg
    · have ii := iK hM hc th st hq ha' hp' _ (.inr oG) (mk1 θ)
      refine (norm_integral_le_of_norm_le (ii.1.const_mul _) (ae_of_all _ fun ω => bd θ hθ y hy ω)).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ii.2 (mul_nonneg B1 A0)

/-! ### ratios and corrections of one label -/
variable (hE : CN.El mG ok agree c R₀ j L)
include hM hc th hk st h0 hσ hW hP hK hE in
theorem trial_rel {n : ℕ} {q : Tr M n} (hq : TCl L.anchor (c.Rj R₀ j) q) (i : Fin n) (ω : M.Hist) (G : ML M)
    (h : ¬ M.has (M.B L.anchor (4 * c.Rj R₀ j)) G) : Tj x r (fun z => GAi U L (σ z) q i ω G) (trialJ W P K q i ω G) := by
  unfold trialJ GAi ratioJ; dsimp only
  by_cases ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G)
  · simp only [if_pos ha, div_eq_mul_inv]
    have pl := CN.plainQ hM hc th (hq i) h ω
    have N := num_rel hM hc th hk st h0 hσ hW hP hE.o hK hE.S hE.k (hq i) ha pl
    have De := den_rel hM hc th st h0 hσ hW hP (hq i) ha pl
    have nz : ∀ z ∈ Bl r, Dint (g := 0) U (σ z) (q.2 i) (M.ext (q.2 i) ω G) ≠ 0 := fun z hz =>
      (CN.NDle hM hc th hk st hE.o hE.S hE.r hE.k (hq i) ha pl ⟨ω, G, rfl⟩ (hσ z hz).le).1
    exact N.mul h0 (De.inv h0 (nz 0 (Metric.mem_ball_self h0)) (DifferentiableOn.fun_inv De.hol nz) nz)
  · simp only [if_neg ha]; exact Tj.zero h0

include hM hc th hk st h0 hσ hW hP hK hE in
theorem GA_rel (ω : M.Hist) (G : ML M) : Tj x r (fun z => GA U L (c.Rj R₀ j) (σ z) ω G) (correctionJ W P K (c.Rj R₀ j) ω G) := by
  have b0 : 0 ≤ L.book c.c₀ := mul_nonneg hE.o.A0 (Real.exp_pos _).le
  unfold GA excl correctionJ excludeJ
  by_cases h : M.has (M.B L.anchor (4 * c.Rj R₀ j)) G
  · simp only [if_pos h]; exact Tj.zero h0
  · simp only [if_neg h]
    haveI := (CN.tr_ok hM hc th st L.anchor (M.nT 0 (c.Rj R₀ j))).1
    have t := (CN.tr_ok hM hc th st L.anchor (M.nT 0 (c.Rj R₀ j))).2
    refine jint (b := fun _ => 6 * c.Rj R₀ j ^ 6 * L.book c.c₀) h0 (t.mono fun q hq => ?_) (fun y hy => ?_) (t.mono fun q hq y hy => ?_) (integrable_const _)
    · exact Tj.sum h0 Finset.univ fun i _ => trial_rel hM hc th hk st h0 hσ hW hP hK hE hq i ω G h
    · exact ((CN.GAsum_meas hM hc th st hE (σ y) _ G).comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable
    · exact C_16_sum _ (fun i => CN.GAi_le hM hc th hk st hE hq i h (hσ y hy).le) b0 (hM.geo.nT 0 _ (Rj_ge0 hc th.h1 j))

variable (hH : RF x r σ H)
include hM hc th hk st h0 hσ hW hP hH in
theorem V_rel : RP x r σ (newPotJ W P H (c.Rj R₀ j) (2 ^ j) j) := fun a ω G =>
  GA_rel hM hc th hk st h0 hσ hW hP (hH a.1) (CN.El.of hM hc th st a.1 a.2) ω G

include hM hc th hk st h0 hσ hW hP hH in
/-- the new potential, restricted to any set of cells -/
theorem Von_rel (X : Finset M.Cell) (ω : M.Hist) (G : ML M) :
    Tj x r (fun z => (Vpot U F (c.Rj R₀ j) (2 ^ j) j).on X (σ z) ω G) ((newPotJ W P H (c.Rj R₀ j) (2 ^ j) j).on X ω G) := by
  have V1 := CN.V17 hM hc th hk st
  have V2 := CN.Vok hM hc th hk st
  obtain ⟨b, b0, b1, b2, b3⟩ := maj (c := CN.cV c) (CN.cV_ok hc) th.h1 V1 (fun a => (V2 a).1) X (fun _ => 1) fun _ => zero_le_one
  have vr := V_rel hM hc th hk st h0 hσ hW hP hH
  refine (Tj.tsum (b := b) h0 (fun a => ?_) (fun a y hy => ?_) b2).1
  · unfold PotJ.read; by_cases h : Disjoint ((Vpot U F (c.Rj R₀ j) (2 ^ j) j).sup a) X
    · simp only [if_pos h]; exact Tj.zero h0
    · simp only [if_neg h]; exact vr a ω G
  · dsimp only; split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      rw [h4, one_mul]; exact toR h3 (hσ y hy).le _ _

include hM hc th hk st h0 hσ hW hP hH in
theorem res_rel (Q : M.Cb) (ω : M.Hist) (G : ML M) :
    Tj x r (fun z => resF U F (c.Rj R₀ j) (2 ^ j) j Q (σ z) ω G) (resJ W P H (c.Rj R₀ j) (2 ^ j) j Q ω G) :=
  (Tj.one h0).sub h0 (((Von_rel hM hc th hk st h0 hσ hW hP hH (M.cells Q) ω G).neg h0).expZ h0)

#print axioms num_rel
#print axioms GA_rel
#print axioms res_rel
end stage
end FH.W14.Rel
