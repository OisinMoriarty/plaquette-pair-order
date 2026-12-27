/-
K9_Seam. The two representatives 0 and J of the seam of the time circle give
the same readouts: every function of the expansion has the same jet when a
density time 0 is replaced by J, at EVERY history and mark list. Reason: the
conditional kernels are carried by words which close through the seam (`Kin`),
and the failed visits close by `Valid true`.
-/
import FH.V84S_Field
import FH.C86B_Kernel
import FH.C86B_Closed

open MeasureTheory Filter FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z

/-! ### stages see the inner weights only through the kernels -/
section recursion
variable {α : Type} [Fintype α] {M : PM} {W W' : InnerJ α M}

theorem intJ_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Jet α} (h : ∀ᵐ ω ∂μ, f ω = g ω) : intJ μ f = intJ μ g :=
  funext fun u => integral_congr_ae (h.mono fun _ hω => congrFun hω u)

theorem trialJ_ae (h : ∀ Q G e, ∀ᵐ ω ∂M.ker 0 Q G e, W.wi Q ω = W'.wi Q ω) {U : Pot M} {L : Label M 0} (P : PotJ α U) (K : LabelJ α L)
    {n : ℕ} (q : Tr M n) (i : Fin n) (ω G) : trialJ W P K q i ω G = trialJ W' P K q i ω G := by
  have ins (Q G e G') : ∀ᵐ ω ∂M.ker 0 Q G e, insideJ W P Q G' ω = insideJ W' P Q G' ω :=
    (h Q G e).mono fun ω hω => congrArg (· * _) hω
  have hd (e) : denJ W P (q.2 i) e = denJ W' P (q.2 i) e := intJ_ae (ins (q.2 i) ∅ e ∅)
  have hn (e) : numJ W P K q i e = numJ W' P K q i e :=
    congrArg (intJ L.π) (funext fun θ => intJ_ae ((ins (q.2 i) (L.marks θ.1) e (L.marks θ.1)).mono fun ω hω =>
      congrArg (fun z => z * _ * _) hω))
  exact congrArg₂ (ratioJ _) (hn _) (hd _)

theorem stageJ_ae (h : ∀ Q G e, ∀ᵐ ω ∂M.ker 0 Q G e, W.wi Q ω = W'.wi Q ω) (c : Cst) (R₀ : ℝ) {F₀ : Fam M 0} (H₀ : FamJ α F₀) (k : ℕ) :
    stageJ W c R₀ H₀ k = stageJ W' c R₀ H₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have t {U : Pot M} {L : Label M 0} (P : PotJ α U) (K : LabelJ α L) {n : ℕ} (q : Tr M n) (i ω G) :
      trialJ W P K q i ω G = trialJ W' P K q i ω G := trialJ_ae h P K q i ω G
    have cc {U : Pot M} {L : Label M 0} (P : PotJ α U) (K : LabelJ α L) : correctionJ W P K = correctionJ W' P K := by
      funext R ω G; unfold correctionJ triesJ; simp only [t]
    have np {U : Pot M} {F : Fam M 0} (P : PotJ α U) (H : FamJ α F) (R b j) : newPotJ W P H R b j = newPotJ W' P H R b j := by
      unfold newPotJ; simp only [cc]
    have rs {U : Pot M} {F : Fam M 0} (P : PotJ α U) (H : FamJ α F) (R b j) : resJ W P H R b j = resJ W' P H R b j := by
      funext Q ω G; unfold resJ; rw [np]
    have pt {U : Pot M} {F : Fam M 0} (P : PotJ α U) (H : FamJ α F) (R b c₀) : particleJ W P H R b c₀ = particleJ W' P H R b c₀ := by
      funext p; cases p with
      | inl a => rfl
      | inr a => unfold particleJ; simp only [cc]
    have nf {U : Pot M} {F : Fam M 0} (P : PotJ α U) (H : FamJ α F) (R b j c₀ ε) : newFamJ W P H R b j c₀ ε = newFamJ W' P H R b j c₀ ε := by
      unfold newFamJ clusterJ trueResJ dumResJ; simp only [pt, rs, t]
    rw [stageJ, stageJ, ih]
    unfold stepJ
    simp only [np, nf]
end recursion

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E : Type} [Fintype T] [Fintype E]

/-- the same point of the time circle, 0 and J identified -/
def SameT (J : ℕ) (s t : ℝ) : Prop := s = t ∨ (s = 0 ∧ t = J) ∨ (s = J ∧ t = 0)

theorem proxy_seam {Q : Box} {w0 w1 : Pl d → Letter} {ω : Hs d} (hc : Can J ω) (hk : Kin Q J w0 w1 ω) (x : Pl d) {s t : ℝ}
    (h : SameT J s t) : FH.C86B.proxy Q J ω x s = FH.C86B.proxy Q J ω x t := by
  have key : FH.C86B.proxy Q J ω x 0 = FH.C86B.proxy Q J ω x J := by
    unfold FH.C86B.proxy
    by_cases hx : inS Q x ∧ inT Q J 0
    · rw [if_pos hx, if_pos ⟨hx.1, (FH.C86B.inT_J Q).2 hx.2⟩, hk.2.2 x hx, FH.C86B.vl_zero hc]
    · rw [if_neg hx, if_neg fun h' => hx ⟨h'.1, (FH.C86B.inT_J Q).1 h'.2⟩]
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact key
  · exact key.symm

theorem failed_seam {Z : Finset (Sl d × Fin J)} {θ : (Ysy b ε hor d).Ω} (hc : cfg b ε hor d J Z θ) (x : Pl d) {s t : ℝ} (h : SameT J s t) :
    FH.C86B.failedQ b ε hor θ x s = FH.C86B.failedQ b ε hor θ x t := by
  have e := FH.C86B.seam_eq b ε hor hc.1 hc.2.1
  unfold FH.C86B.failedQ
  rcases h with q | ⟨q, q'⟩ | ⟨q, q'⟩
  · rw [q]
  · rw [q, q', e]
  · rw [q, q', e]

theorem prim_seam {κ : ℝ} {u u' : T → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (hu' : ∀ t, 0 ≤ u' t ∧ u' t ≤ J) (h : ∀ t, SameT J (u t) (u' t))
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a γ G θ s) :
    ((C86Z.Physical.primaryJ b ε P hor d J κ (Readout.sample u hu) τ 0).lab a).val γ G θ s =
      ((C86Z.Physical.primaryJ b ε P hor d J κ (Readout.sample u' hu') τ 0).lab a).val γ G θ s := by
  by_cases hc : cfg b ε hor d J a.1 θ.1
  · refine congrArg (fun F => pathJ (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ s (C86Z.Physical.turn 1)) F
      (fun i => C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 i)) (fun i => τ (θ.1.2 i) (θ.1.1.2.1 i)) 0) ?_
    funext t x
    exact congrArg Complex.ofReal (failed_seam hc x (h t))
  · have h0 : ((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ s (C86Z.Physical.turn 1) = 0 := if_neg hc
    have z (F : T → Pl d → ℂ) : pathJ (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ s (C86Z.Physical.turn 1)) F
      (fun i => C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 i)) (fun i => τ (θ.1.2 i) (θ.1.1.2.1 i)) 0 = 0 := by
      rw [h0]
      unfold pathJ
      rw [show (Jet.base 0 : Jet (Coord T (Pl d) E)) = 0 from map_zero Jet.scalar, zero_mul]
    exact (z _).trans (z _).symm

/-- **seam**: the potential does not see which representative is used -/
theorem pot_seam {u u' : T → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (hu' : ∀ t, 0 ≤ u' t ∧ u' t ≤ J) (h : ∀ t, SameT J (u t) (u' t))
    (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) :
    Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N = Interface.potN b ε P hor d J c R₀ (Readout.sample u' hu') ρ τ N := by
  have hW : ∀ Q G e, ∀ᵐ ω ∂(pmC d J P hor).ker 0 Q G e,
      (C86Z.Physical.inside P hor d J (Readout.sample u hu) ρ 0).wi Q ω = (C86Z.Physical.inside P hor d J (Readout.sample u' hu') ρ 0).wi Q ω := by
    intro Q G e
    have k : ∀ᵐ γ : HB d J ∂kerC P 0 Q.1 G e, Kin Q.1 J e.1 e.2.1 γ.1 :=
      ker_ae Q.1 G e (Kin_meas Q.1 _ _) fun _ _ _ _ _ hk => hk
    refine k.mono fun γ hk => ?_
    unfold C86Z.Physical.inside
    dsimp only
    congr 1
    funext t x
    change ((FH.C86B.proxy Q.1 J γ.1 x (u t) : ℝ) : ℂ) = ((FH.C86B.proxy Q.1 J γ.1 x (u' t) : ℝ) : ℂ)
    rw [proxy_seam γ.2 hk x (h t)]
  have hH : C86Z.Physical.primaryJ b ε P hor d J c.κ (Readout.sample u hu) τ 0 =
      C86Z.Physical.primaryJ b ε P hor d J c.κ (Readout.sample u' hu') τ 0 := by
    refine congrArg FamJ.mk (funext fun a => congrArg LabelJ.mk (funext fun γ => funext fun G => funext fun θ => funext fun s => ?_))
    exact prim_seam hu hu' h τ a γ G θ s
  change (stageJ _ c R₀ _ N).pot = (stageJ _ c R₀ _ N).pot
  rw [hH, stageJ_ae hW]

/-- the bare densities agree at closed histories -/
theorem dens_seam {γ : HB d J} (hc : cls J γ.1) {u u' : T → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (hu' : ∀ t, 0 ≤ u' t ∧ u' t ≤ J)
    (h : ∀ t, SameT J (u t) (u' t)) : V84Z.dens d J (Readout.sample u hu) γ = V84Z.dens d J (Readout.sample u' hu') γ := by
  funext t x
  change (((vl γ.1 x (u t)).n : ℝ) : ℂ) = (((vl γ.1 x (u' t)).n : ℝ) : ℂ)
  have k : vl γ.1 x J = vl γ.1 x 0 := by rw [hc.2 x, FH.C86B.vl_zero γ.2]
  rcases h t with q | ⟨q, q'⟩ | ⟨q, q'⟩
  · rw [q]
  · rw [q, q', k]
  · rw [q, q', k]

theorem closed_ae : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, cls J γ.1 :=
  C86.law_ac.ae_le ((FH.C86B.closed_muB P ∅).mono fun _ h => h.closes)
end FH.K9
#print axioms FH.K9.pot_seam
#print axioms FH.K9.dens_seam
#print axioms FH.K9.closed_ae
