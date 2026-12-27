/-
FH.W18_Asm. The assembly `Asm.AsmP` (`FH.W18.asmP`).
`main`: for a slot with coordinates x the sum over the lists at the stages 0 and i+1 has the same coefficient. Chain: the actual sum is
that of the probed model (`Twist.twist`), this is that of the retained histories (`RQ.stages`, `Twist.zP_keep`), and there
`Rel.zJ_indep` applies with `Spin.Book` (`W19.bookP`).
`vac0`: the constant term of the sum does not depend on the slopes nor on the coordinates; needed only if S and E are both empty,
where no x exists.
-/
import FH.W19_Book
import FH.W18_Thr
import FH.RQ_Truth
import FH.W14_Final
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.W18.Asm
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W13 FH.W13.Junction FH.W14.Probe FH.W14.Rel FH.W14.Twist FH.W14.Asm
open FH.RiskH.NP.Part (keep moves agrees fam Cover)
open FH.RiskH.NP.General (chosen)
open FH.RiskH.NP.Spin (lw Book)

/-! ### constant terms -/
section vac
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ)

/-- the constant term: no jets, no slopes -/
def Z0 (N : ℕ) : ℂ := ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' A : Fin n → (famN b ε P hor d J c R₀ N).ι,
  if Pairwise fun i j => Disjoint ((famN b ε P hor d J c R₀ N).lab (A i)).S ((famN b ε P hor d J c R₀ N).lab (A j)).S then
    ∫ θ, ∫ γ, Complex.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ (marksOf b ε P hor d J c R₀ N A θ)) *
      ∏ i, ((famN b ε P hor d J c R₀ N).lab (A i)).f γ (marksOf b ε P hor d J c R₀ N A θ) (θ i).1 (θ i).2 0
        ∂muB P J 0 (marksOf b ε P hor d J c R₀ N A θ) ∂Measure.pi fun i => ((famN b ε P hor d J c R₀ N).lab (A i)).π
  else 0

variable {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

theorem whole0 (γ : HB d J) : Jet.zeroProbe (Interface.wholeJ d J r ρ γ) = 1 := by
  unfold Interface.wholeJ
  rw [zero_path]; simp

theorem on0 (N : ℕ) (X : Finset (RC d J)) (γ : HB d J) (G : ML (pmC d J P hor)) :
    Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on X γ G) = (Interface.scalN b ε P hor d J c R₀ N).on X 0 γ G := by
  unfold PotJ.on
  rw [zero_sumJ]
  refine tsum_congr fun a => ?_
  unfold PotJ.read
  split_ifs
  · exact map_zero _
  · exact (torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1 a γ G

theorem vac0 (N : ℕ) : allJ b ε P hor d J c R₀ r ρ τ N FH.W13.Slot.vacant = Z0 b ε P hor d J c R₀ N := by
  change ∑' n : ℕ, Jet.zeroProbe (lenJ b ε P hor d J c R₀ r ρ τ N n) = _
  refine tsum_congr fun n => ?_
  unfold lenJ
  rw [map_mul, Jet.zeroProbe_base, zero_sumJ]
  refine congrArg _ (tsum_congr fun A => ?_)
  unfold listJ
  split_ifs with h
  · change ∫ θ, ∫ γ, Jet.zeroProbe (listF b ε P hor d J c R₀ r ρ τ N A θ γ) ∂_ ∂_ = _
    refine congrArg _ (funext fun θ => congrArg _ (funext fun γ => ?_))
    unfold listF
    rw [map_mul, map_mul, whole0, zero_expJ, on0, one_mul, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).2 (A i) γ _ _ _)
  · exact map_zero _
end vac

/-! ### slopes -/
theorem phase_re {X E : Type} [Fintype E] {f : ℝ → X → E → ℂ} {ζ : E → ℂ} (h : ∀ s a e, ∃ x : ℝ, f s a e = ζ e * x) (hm : ∀ a e, Measurable fun s => f s a e) :
    ∃ f' : ℝ → X → E → ℝ, f = cx ζ f' ∧ (∀ a e, Measurable fun s => f' s a e) ∧ ∀ s a e, |f' s a e| ≤ (∑ e, ‖ζ e‖⁻¹) * ‖f s a e‖ := by
  refine ⟨fun s a e => (f s a e / ζ e).re, ?_, fun a e => Complex.measurable_re.comp ((hm a e).div_const _), fun s a e => ?_⟩
  · funext s a e
    obtain ⟨x, hx⟩ := h s a e
    show f s a e = ζ e * ((f s a e / ζ e).re : ℂ)
    by_cases z : ζ e = 0
    · rw [hx, z]; simp
    · rw [hx, mul_div_cancel_left₀ _ z, Complex.ofReal_re]
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun e => ‖ζ e‖⁻¹) (fun _ _ => by positivity) (Finset.mem_univ e)) (norm_nonneg _)

/-- a majorant on a set of full measure -/
theorem maj_keep {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Set Ω} (hT : MeasurableSet T) (h : ∀ᵐ ω ∂μ, ω ∈ T) {m : Ω → ℝ} {C : ℝ}
    (a : Integrable m μ) (b : ∫ ω, m ω ∂μ ≤ C) :
    Integrable (fun ω : T => m ω.1) (μ.comap Subtype.val) ∧ ∫ ω : T, m ω.1 ∂μ.comap Subtype.val ≤ C := by
  have me : MeasurableEmbedding (Subtype.val : T → Ω) := MeasurableEmbedding.subtype_coe hT
  have mp : (μ.comap (Subtype.val : T → Ω)).map Subtype.val = μ := FH.RiskH.Part.map_val hT h
  refine ⟨(me.integrable_map_iff (μ := μ.comap Subtype.val) (g := m)).1 (by rw [mp]; exact a), ?_⟩
  have e := me.integral_map (μ := μ.comap Subtype.val) m
  rw [mp] at e; rw [← e]; exact b

theorem dpos {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h : 1 ≤ R₀) (i : ℕ) : 0 < c.del R₀ (i + 1) := by
  have a : 0 < c.Rj R₀ i := mul_pos (by linarith) (pow_pos (by linarith [hc.r.1]) _)
  show 0 < c.cs / c.Rj R₀ i ^ 10
  exact div_pos hc.s.1 (pow_pos a _)

/-- a small ball is mapped into the disc -/
theorem small {d : ℕ} [NeZero d] {S E : Type} (lam : ℝ) (x : Fin 4 → Coord S (Pl d) E) (ζ : E → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z ∈ (FH.W14.Bl r), ‖chg d lam x ζ z‖ < δ := by
  have k : Continuous (chg d lam x ζ) := continuous_pi fun i => (continuous_const.mul (continuous_apply i)).div_const _
  have z : chg d lam x ζ 0 = 0 := by funext i; simp [chg]
  obtain ⟨r, r0, h⟩ := Metric.continuousAt_iff.1 k.continuousAt δ hδ
  exact ⟨r, r0, fun y hy => by have := h (Metric.mem_ball.1 hy); rwa [z, dist_zero_right] at this⟩

/-! ### the actual sum on the probed, retained model -/
section chain
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {S E : Type} [Fintype S] [Fintype E]
  (c : Cst) (R₀ lam : ℝ) (u : S → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (ρ' : ℝ → Ac d → E → ℝ) (τ' : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord S (Pl d) E)
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

/-- jets of the inner density -/
def W1 : InnerJ (Coord S (Pl d) E) (pmP P hor d J u ρ' x lam) := ⟨(inside P hor d J (Readout.sample u hu) ρ 0).wi⟩
/-- jets of the start family -/
def H1 : FamJ (Coord S (Pl d) E) (famP P hor d J u ρ' x lam b ε c.κ τ') :=
  jF (primaryJ b ε P hor d J c.κ (Readout.sample u hu) τ 0) (stP P hor d J u x lam b ε c.κ τ')

theorem cov : Cover (pmP P hor d J u ρ' x lam) 0 (chosen 0 d J) (FH.RiskH.NP.General.good 0) := by
  have k := FH.RiskH.NP.General.cover 0 d J P hor
  exact ⟨k.ms, k.mu, k.take, k.ker⟩

theorem all_eq (N : ℕ) :
    zJ (M := MP P hor d J lam u ρ' x) (fun γ => Interface.wholeJ d J (Readout.sample u hu) ρ γ.1)
      (stageJ (RQ.resW (chosen 0 d J) (W1 P hor d J lam u hu ρ' x ρ)) c R₀ (RQ.resF (chosen 0 d J) (H1 b ε P hor d J c lam u hu ρ' τ' x τ)) N).pot
      (stageJ (RQ.resW (chosen 0 d J) (W1 P hor d J lam u hu ρ' x ρ)) c R₀ (RQ.resF (chosen 0 d J) (H1 b ε P hor d J c lam u hu ρ' τ' x τ)) N).fam =
    allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N := by
  have k := cov P hor d J lam u ρ' x
  have e1 := RQ.stages k (W1 P hor d J lam u hu ρ' x ρ) (H1 b ε P hor d J c lam u hu ρ' τ' x τ) c R₀ N
  obtain ⟨ψ, φ, e2⟩ := twist (w := wP d J u ρ' x lam) (wi := fun Q : CbB d J => wiP d J u ρ' x lam Q.1) (wo := fun Q : CbB d J => woP d J u ρ' x lam Q.1)
    (inside P hor d J (Readout.sample u hu) ρ 0) (primaryJ b ε P hor d J c.κ (Readout.sample u hu) τ 0) (stP P hor d J u x lam b ε c.κ τ') c R₀ N
  refine (congrArg (zP (M := MP P hor d J lam u ρ' x) fun γ => Interface.wholeJ d J (Readout.sample u hu) ρ γ.1) e1).trans ?_
  refine (zP_keep (M := pmP P hor d J u ρ' x lam) k (Interface.wholeJ d J (Readout.sample u hu) ρ) _).trans ?_
  refine (congrArg (zP (M := pmP P hor d J u ρ' x lam) (Interface.wholeJ d J (Readout.sample u hu) ρ)) e2).trans ?_
  exact zP_tw (M := pmC d J P hor) _ _ ψ φ
end chain

/-! ### one slot -/
theorem main (hMd : MdP) (hMod : ModP) (hRw : RwP) (hRf : RfP) (hRd : RdP) {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
    {S E : Type} [Fintype S] [Fintype E] {c : Cst} {R₀ A : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {B : ℝ} {i : ℕ}
    (hd : FH.W14.Reduce.Data b ε μ P hor d ρ τ O B) (hC : R6.cC2 P ≤ c.Cn) (hc : c.Ok) (hp : FH.W14.Final.Phase b ε hor d ρ τ)
    (th : R6.Th (lw c A) c5 R₀) (bd : FH.RiskH.NP.Track.Bound (lw c A) c5 14 R₀) (he : RQ.EarlierT b ε P hor d J c R₀ A (i + 1))
    (u : S → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (x : Fin 4 → Coord S (Pl d) E) (s : Finset (Fin 4)) :
    allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ (i + 1) (FH.W14.mask x s) = allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 (FH.W14.mask x s) := by
  obtain ⟨ζ, p1, p2⟩ := hp
  obtain ⟨ρ', rfl, mρ, bρ⟩ := phase_re p1 hd.ordm
  obtain ⟨τ', rfl, mτ, bτ⟩ := phase_re p2 hd.vertm
  set K : ℝ := ∑ e, ‖ζ e‖⁻¹
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  have bρ' : ∀ s a e, |ρ' s a e| ≤ K * B := fun s a e => (bρ s a e).trans (mul_le_mul_of_nonneg_left
    ((Finset.single_le_sum (f := fun e => ‖cx ζ ρ' s a e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)).trans (hd.ord s a)) K0)
  have bτ' : ∀ s v e, |τ' s v e| ≤ K * B * (1 + (v.1.deg : ℝ)) := fun s v e => (bτ s v e).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun e => ‖cx ζ τ' s v e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)).trans (hd.vert s v)) K0)
  have hτ : 0 ≤ P.τ := by rw [hd.tau]; exact hd.good.τpos.le
  obtain ⟨l1, q1, H1'⟩ := FH.W19.bookP hMod hd.good b ε P hor d J S E c R₀ A (K * B) i u ρ' τ' x hd.eps hd.even hd.four hτ hC hc hu mρ bρ' mτ bτ' th bd he
  obtain ⟨l2, q2, H2⟩ := hMd P hor d J S E u ρ' x (K * B) hτ hu mρ bρ'
  set lam := min l1 l2
  have l0 : 0 < lam := lt_min q1 q2
  have bk := H1' lam l0 (min_le_left _ _)
  obtain ⟨-, m, C, C0, m1, m2⟩ := H2 lam l0 (min_le_right _ _)
  have R1 : 1 ≤ R₀ := th.h1
  obtain ⟨r, r0, hr⟩ := small lam x ζ (dpos hc R1 i)
  haveI : Nonempty (Coord S (Pl d) E) := ⟨x 0⟩
  have le8 : ∀ z ∈ (FH.W14.Bl r), ‖chg d lam x ζ z‖ ≤ 1 / 8 := fun z hz => ((hr z hz).le.trans (del_mon hc R1 (Nat.zero_le _))).trans hc.s.2.2
  have k := cov P hor d J lam u ρ' x
  have rd : RD (M := MP P hor d J lam u ρ' x) x r (chg d lam x ζ) (fun γ => Interface.wholeJ d J (Readout.sample u hu) (cx ζ ρ') γ.1) :=
    ⟨hRd P hor d J S E lam r u hu ρ' ζ x l0 r0, fun γ => m γ.1, C, C0, fun z hz γ => m1 _ (le8 z hz) γ.1, fun G => by
      exact maj_keep (μ := muB P J 0 G) k.ms (k.mu G) (m2 G).1 (m2 G).2⟩
  have rf' : RF (M := MP P hor d J lam u ρ' x) x r (chg d lam x ζ) (RQ.resF (chosen 0 d J) (H1 b ε P hor d J c lam u hu ρ' τ' x (cx ζ τ'))) :=
    fun Z => ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun θ _ t _ γ G => hRf b ε P hor d J S E c lam r u hu ρ' τ' ζ x l0 r0 Z γ G θ t⟩
  have z := zJ_indep bk x r0 hr rd (hRw P hor d J S E lam r u hu ρ' ζ x l0 r0) rf' (le_refl (i + 1)) s
  have a := all_eq b ε P hor d J c R₀ lam u hu ρ' τ' x (cx ζ ρ') (cx ζ τ')
  exact (congrFun (a (i + 1)) _).symm.trans (z.trans (congrFun (a 0) _))

/-- the constant terms, by the case of one sample time -/
theorem vacs (hMd : MdP) (hMod : ModP) (hRw : RwP) (hRf : RfP) (hRd : RdP) {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
    {E : Type} [Fintype E] {c : Cst} {R₀ A : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {B : ℝ} {i : ℕ}
    (hd : FH.W14.Reduce.Data b ε μ P hor d ρ τ O B) (hC : R6.cC2 P ≤ c.Cn) (hc : c.Ok) (hp : FH.W14.Final.Phase b ε hor d ρ τ)
    (th : R6.Th (lw c A) c5 R₀) (bd : FH.RiskH.NP.Track.Bound (lw c A) c5 14 R₀) (he : RQ.EarlierT b ε P hor d J c R₀ A (i + 1)) :
    Z0 b ε P hor d J c R₀ (i + 1) = Z0 b ε P hor d J c R₀ 0 := by
  have hu : ∀ t : Unit, 0 ≤ (fun _ : Unit => (0:ℝ)) t ∧ (fun _ : Unit => (0:ℝ)) t ≤ J := fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩
  have p : Pl d := Classical.choice inferInstance
  have m := main hMd hMod hRw hRf hRd hd hC hc hp th bd he (fun _ : Unit => 0) hu (fun _ => .inl ((), p)) ∅
  rw [FH.W14.mask_empty, vac0, vac0] at m
  exact m
end FH.W18.Asm

namespace FH.W18
open Classical FH.PA FH.PB FH.R6 FH.C FH.C86Z FH.W13 FH.W14.Probe FH.W14.Rel FH.W14.Asm FH.W18.Asm
open FH.RiskH.NP.Spin (lw)

/-- **the assembly** -/
theorem asmP : FH.W14.Asm.AsmP := by
  intro _ hMd hMod _ _ hThr hRw hRf hRd D c A hc
  have key : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → 0 ≤ A → 69984 * c.Cv ^ 2 ≤ c.C4 → R6.Th (lw c A) c5 R₀ ∧ FH.RiskH.NP.Track.Bound (lw c A) c5 14 R₀ := by
    by_cases h : 0 ≤ A ∧ 69984 * c.Cv ^ 2 ≤ c.C4
    · obtain ⟨R₁, r1, H⟩ := hThr c A hc ⟨hc.c0, hc.k, hc.v, hc.K1, hc.r, hc.n, hc.P, hc.s, hc.pos.1, h.1, hc.pos.2.2⟩ h.2
      exact ⟨R₁, r1, fun R₀ hR _ _ => H R₀ hR⟩
    · exact ⟨1, le_rfl, fun R₀ _ a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨R₁, r1, H⟩ := key
  refine ⟨R₁, r1, fun R₀ hR b ε μ P hor d J _ _ S E _ _ ρ τ O B N hd _ hC hp he => ?_⟩
  cases N with
  | zero => exact FH.RQ.Truth.indep_zero
  | succ i =>
    have v := he 0 (Nat.succ_pos i)
    obtain ⟨th, bd⟩ := H R₀ hR v.hc.pos.2.1 v.h4
    intro u hu
    funext w
    by_cases e : Nonempty (Coord S (Pl d) E)
    · obtain ⟨x, hx⟩ := FH.W14.mask_all w
      rw [← hx]
      exact main hMd hMod hRw hRf hRd hd hC hc hp th bd he u hu x _
    · have w0 : w = FH.W13.Slot.vacant := by
        funext j
        cases q : w j with
        | none => rfl
        | some a => exact absurd ⟨a⟩ e
      rw [w0, vac0, vac0]
      exact vacs hMd hMod hRw hRf hRd hd hC hc hp th bd he
#print axioms asmP
end FH.W18
