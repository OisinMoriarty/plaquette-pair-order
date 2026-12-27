/-
FH.W14_Sum. The sum (C5) and its jet: `zJ`. If potential, family and density are related by `Tj`, so are the sums (`zrep_rel`).
With `Book.trace` (C.5 at all stages): the jet of the sum does not depend on the stage (`zJ_indep`).
-/
import FH.W14_Stage
import FH.CN_PC11e
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Rel
open Classical FH FH.C FH.PB FH.R6 FH.C86Z FH.W13 FH.PF
open FH.R5 (TC TCl Ok5)

variable {α : Type} [Fintype α] {x : Fin 4 → α} {r : ℝ} {σ : Fld → Fld}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ} {j : ℕ} {U : Pot M} {F : Fam M 0}

section defs
variable (wJ : M.Hist → Jet α) (P : PotJ α U) (H : FamJ α F)
def mk {n : ℕ} (A : Fin n → F.ι) (θ : ∀ i, (F.lab (A i)).Θ) : ML M := Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1
def liJ {n : ℕ} (A : Fin n → F.ι) : Jet α :=
  if Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S then
    intJ (Measure.pi fun i => (F.lab (A i)).π) fun θ => intJ (M.mu 0 (mk A θ)) fun γ =>
      wJ γ * expJ (P.on Finset.univ γ (mk A θ)) * ∏ i, (H.lab (A i)).val γ (mk A θ) (θ i).1 (θ i).2
  else 0
def zJ : Jet α := sumJ fun n : ℕ => Jet.base ((n.factorial : ℂ)⁻¹) * sumJ fun A : Fin n → F.ι => liJ wJ P H A
end defs

/-- density: jets and an integrable majorant that does not depend on the marks -/
structure RD (x : Fin 4 → α) (r : ℝ) (σ : Fld → Fld) (wJ : M.Hist → Jet α) : Prop where
  rel : ∀ γ, Tj x r (fun z => M.w (σ z) γ) (wJ γ)
  dom : ∃ (b : M.Hist → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ z ∈ Bl r, ∀ γ, ‖M.w (σ z) γ‖ ≤ b γ) ∧ ∀ G, Integrable b (M.mu 0 G) ∧ ∫ γ, b γ ∂M.mu 0 G ≤ K

theorem on_univ (hN : ∀ a, (U.sup a).Nonempty) (y : Fld) (ω : M.Hist) (G : ML M) : U.on Finset.univ y ω G = U.tot y ω G :=
  tsum_congr fun a => if_neg fun h => by obtain ⟨z, hz⟩ := hN a; exact Finset.disjoint_left.1 h hz (Finset.mem_univ z)

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) (p : R6.CN.Pre5 mG ok agree c R₀ j U F)
  (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG 0 agree c.ys)
  (h0 : 0 < r) (hσ : ∀ z ∈ Bl r, ‖σ z‖ < c.del R₀ j)
  {wJ : M.Hist → Jet α} {P : PotJ α U} {H : FamJ α F} (hw : RD x r σ wJ) (hP : RP x r σ P) (hH : RF x r σ H)

include hc h1 h2 p h0 hσ hP in
theorem on_rel' (X : Finset M.Cell) (ω : M.Hist) (G : ML M) : Tj x r (fun z => U.on X (σ z) ω G) (P.on X ω G) := by
  obtain ⟨b, b0, b1, b2, b3⟩ := maj hc h1 p.c17 (fun a => (p.pot a).1) X (fun _ => 1) fun _ => zero_le_one
  refine (Tj.tsum (b := b) h0 (fun a => ?_) (fun a y hy => ?_) b2).1
  · unfold PotJ.read; by_cases h : Disjoint (U.sup a) X
    · simp only [if_pos h]; exact Tj.zero h0
    · simp only [if_neg h]; exact hP a ω G
  · dsimp only; split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      have g := (p.pot a).1
      rw [h4, one_mul]; exact toR h3 ((hσ y hy).le.trans (del_mon hc h1 (by omega))) _ _

include hM hc h1 h2 p hN md in
theorem facts {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) : (∃ K, EO mG 0 (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) K) ∧ ∀ a, LO mG agree y (F.lab a) := by
  obtain ⟨K, h⟩ := md.eo (hy.trans (del_mon hc h1 (Nat.zero_le j)))
  exact ⟨⟨_, EO.exp md.ev h (PF.CN.tot_meas hM p.pot hN y) fun ω G => PF.CN.tot_bd hc h1 h2 p.c17 p.pot hN hy ω G⟩,
    fun a => LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (p.lab a).1 hy⟩

include hM hc h1 h2 p hN md h0 hσ hw hP hH in
/-- one list -/
theorem li_rel : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (A : Fin n → F.ι),
    let T : Fld → ℂ := fun z => if Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S then
      ∫ θ, ∫ ω, M.w (σ z) ω * Complex.exp (U.tot (σ z) ω (mk A θ)) * ∏ i, (F.lab (A i)).f ω (mk A θ) (θ i).1 (θ i).2 (σ z)
        ∂M.mu 0 (mk A θ) ∂Measure.pi fun i => (F.lab (A i)).π else 0
    Tj x r T (liJ wJ P H A) ∧ ∀ z ∈ Bl r, ‖T z‖ ≤ C * ∏ i, (F.lab (A i)).A := by
  obtain ⟨b, K, K0, b1, b2⟩ := hw.dom
  let E : ℝ := Real.exp (Fintype.card M.Cell)
  have E0 : 0 < E := Real.exp_pos _
  refine ⟨K * E, by positivity, fun {n} A => ?_⟩
  dsimp only
  unfold liJ
  by_cases hd : Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S
  swap
  · simp only [if_neg hd]
    exact ⟨Tj.zero h0, fun z _ => by rw [norm_zero]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (p.lab (A i)).1.A0)⟩
  simp only [if_pos hd]
  have A0 : 0 ≤ ∏ i, (F.lab (A i)).A := Finset.prod_nonneg fun i _ => (p.lab (A i)).1.A0
  choose gk k1 k2 using fun i => hH (A i)
  choose gd g1 g2 g3 using fun i => (p.lab (A i)).1.gd
  haveI := fun i => pi_prob (p.lab (A i)).1
  have good : ∀ᵐ θ ∂Measure.pi (fun i => (F.lab (A i)).π), ∀ i, Gd (F.lab (A i)) (fun t => gd i t ∧ gk i t) (θ i) :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (F.lab (A i)).π) i).ae (Gd_ae (p.lab (A i)).1 ((g1 i).and (k1 i)))
  have bd : ∀ θ : ∀ i, (F.lab (A i)).Θ, (∀ i, Gd (F.lab (A i)) (fun t => gd i t ∧ gk i t) (θ i)) → ∀ z ∈ Bl r, ∀ ω,
      ‖M.w (σ z) ω * Complex.exp (U.tot (σ z) ω (mk A θ)) * ∏ i, (F.lab (A i)).f ω (mk A θ) (θ i).1 (θ i).2 (σ z)‖ ≤ b ω * (E * ∏ i, (F.lab (A i)).A) := fun θ hθ z hz ω => by
    have hy := (hσ z hz).le
    have a1 := b1 z hz ω
    have a2 : ‖Complex.exp (U.tot (σ z) ω (mk A θ))‖ ≤ E := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (PF.CN.tot_bd hc h1 h2 p.c17 p.pot hN hy ω _))
    have a3 : ‖∏ i, (F.lab (A i)).f ω (mk A θ) (θ i).1 (θ i).2 (σ z)‖ ≤ ∏ i, (F.lab (A i)).A := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => f_bd hc (p.lab (A i)).1 (fun t h s hs => (g3 i t h s hs).2.1) (hθ i).1.1 (hθ i).2 ω _ hy
    have b0 : 0 ≤ b ω := (norm_nonneg _).trans a1
    rw [norm_mul, norm_mul]
    calc _ ≤ b ω * E * ∏ i, (F.lab (A i)).A := mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) b0) a3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have bd2 : ∀ θ : ∀ i, (F.lab (A i)).Θ, (∀ i, Gd (F.lab (A i)) (fun t => gd i t ∧ gk i t) (θ i)) → ∀ z ∈ Bl r,
      ‖∫ ω, M.w (σ z) ω * Complex.exp (U.tot (σ z) ω (mk A θ)) * ∏ i, (F.lab (A i)).f ω (mk A θ) (θ i).1 (θ i).2 (σ z) ∂M.mu 0 (mk A θ)‖ ≤ K * E * ∏ i, (F.lab (A i)).A := fun θ hθ z hz => by
    refine (norm_integral_le_of_norm_le ((b2 _).1.mul_const _) (ae_of_all _ fun ω => bd θ hθ z hz ω)).trans ?_
    rw [integral_mul_const, mul_assoc]; exact mul_le_mul_of_nonneg_right (b2 _).2 (by positivity)
  have mm : ∀ z ∈ Bl r, AEStronglyMeasurable (fun θ => ∫ ω, M.w (σ z) ω * Complex.exp (U.tot (σ z) ω (mk A θ)) * ∏ i, (F.lab (A i)).f ω (mk A θ) (θ i).1 (θ i).2 (σ z) ∂M.mu 0 (mk A θ))
      (Measure.pi fun i => (F.lab (A i)).π) := fun z hz => by
    obtain ⟨⟨K', hE⟩, hLO⟩ := facts hM hc h1 h2 p hN md (hσ z hz).le
    exact in_m md.ev hE fun i => hLO (A i)
  refine ⟨jint (b := fun _ => K * E * ∏ i, (F.lab (A i)).A) h0 (good.mono fun θ hθ => ?_) mm (good.mono fun θ hθ z hz => bd2 θ hθ z hz) (integrable_const _), fun z hz => ?_⟩
  · refine jint (b := fun ω => b ω * (E * ∏ i, (F.lab (A i)).A)) h0 (ae_of_all _ fun ω => ?_) (fun z hz => ?_) (ae_of_all _ fun ω z hz => bd θ hθ z hz ω) ((b2 _).1.mul_const _)
    · have o := on_rel' hc h1 h2 p h0 hσ hP Finset.univ ω (mk A θ)
      simp only [on_univ hN] at o
      exact ((hw.rel ω).mul h0 (o.expZ h0)).mul h0 (Tj.prod h0 Finset.univ fun i _ => k2 i (θ i).1 (hθ i).1.2 (θ i).2 (hθ i).2 ω _)
    · obtain ⟨⟨K', hE⟩, -⟩ := facts hM hc h1 h2 p hN md (hσ z hz).le
      refine ((hE.meas.comp (measurable_id.prodMk (measurable_const (a := mk A θ)))).mul (Finset.measurable_prod _ fun i _ => ?_)).aestronglyMeasurable
      obtain ⟨h, mh, eh⟩ := g2 i (σ z)
      have : (fun ω => (F.lab (A i)).f ω (mk A θ) (θ i).1 (θ i).2 (σ z)) = fun ω => h ((ω, mk A θ), θ i) := funext fun ω => eh (θ i).1 (hθ i).1.1 (θ i).2 (hθ i).2 ω _
      rw [this]
      exact mh.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  · refine (norm_integral_le_of_norm_le_const (good.mono fun θ hθ => bd2 θ hθ z hz)).trans (le_of_eq ?_)
    rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one]

include hM hc h1 h2 p hN md h0 hσ hw hP hH in
/-- **the sum (C5)** -/
theorem zrep_rel : Tj x r (fun z => Zrep U F (σ z)) (zJ wJ P H) := by
  obtain ⟨C, C0, li⟩ := li_rel hM hc h1 h2 p hN md h0 hσ hw hP hH
  have A0 : ∀ a, 0 ≤ (F.lab a).A := fun a => (p.lab a).1.A0
  have fin := PF.CN.sF' hM hc h1 p
  have L := ls_fin fin
  have S : Summable fun y : Ls F.ι => ((y.1.factorial : ℝ)⁻¹) * ∏ i, (F.lab (y.2 i)).A := by
    refine (ENNReal.summable_toReal L).congr fun y => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
    refine congrArg₂ (· * ·) (by simp [PF.wf]) ?_
    exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (A0 _)
  have S1 : ∀ n : ℕ, Summable fun A : Fin n → F.ι => ((n.factorial : ℝ)⁻¹) * ∏ i, (F.lab (A i)).A := fun n => S.sigma_factor n
  have S2 : ∀ n : ℕ, Summable fun A : Fin n → F.ι => C * ∏ i, (F.lab (A i)).A := fun n => by
    have f : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact ((S1 n).mul_left (C * n.factorial)).congr fun A => by field_simp
  have t := fun n : ℕ => (Tj.tsum (x := x) h0 (fun A : Fin n → F.ι => (li A).1) (fun A z hz => (li A).2 z hz) (S2 n)).1
  refine (Tj.tsum (b := fun n : ℕ => C * ∑' A : Fin n → F.ι, ((n.factorial : ℝ)⁻¹) * ∏ i, (F.lab (A i)).A) h0 (fun n => (t n).smul h0 _) (fun n z hz => ?_) (S.sigma.mul_left C)).1
  rw [norm_mul]; dsimp only; rw [tsum_mul_left]
  have e : ‖((n.factorial : ℂ)⁻¹)‖ = (n.factorial : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  rw [e, mul_left_comm, ← tsum_mul_left (a := C)]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (S2 n).hasSum fun A => (li A).2 z hz) (by positivity)

/-- **the jet of the sum does not depend on the stage** -/
theorem zJ_indep [Nonempty α] {A : ℝ} {i : ℕ} {F₀ : Fam M 0} {H₀ : FamJ α F₀} {W : InnerJ α M} (u : FH.RiskH.NP.Spin.Book mG Ki ok agree A c R₀ F₀ i) (x : Fin 4 → α)
    (h0 : 0 < r) (hσ : ∀ z ∈ Bl r, ‖σ z‖ < c.del R₀ (i + 1)) (hw : RD x r σ wJ) (hW : RW x r σ W) (hH : RF x r σ H₀) {k : ℕ} (hk : k ≤ i + 1) (s : Finset (Fin 4)) :
    zJ wJ (stageJ W c R₀ H₀ k).pot (stageJ W c R₀ H₀ k).fam (mask x s) = zJ wJ (stageJ W c R₀ H₀ 0).pot (stageJ W c R₀ H₀ 0).fam (mask x s) := by
  have h1 := u.th.h1
  have h2 : 2 * c.C4 ≤ R₀ := u.th.h2
  have key : ∀ m ≤ i + 1, Tj x r (fun z => Zrep (stage c R₀ F₀ m).1 (stage c R₀ F₀ m).2 (σ z)) (zJ wJ (stageJ W c R₀ H₀ m).pot (stageJ W c R₀ H₀ m).fam) := fun m hm => by
    obtain ⟨a, b⟩ := stage_rel u h0 hσ hW hH m hm
    exact zrep_rel u.md u.hc h1 h2 (u.pre hm) (PF.CN.stage_ne u.md u.hc h1 F₀ m) u.m5 h0 (fun z hz => (hσ z hz).trans_le (del_mon u.hc h1 hm)) hw a b
  have a := (key k hk).congr h0 (ψ := fun z => Zrep (Pot.zero M) F₀ (σ z)) fun z hz => u.trace hk _ ((hσ z hz).le.trans (del_mon u.hc h1 hk))
  exact (a.cf s).symm.trans ((key 0 (Nat.zero_le _)).cf s)

#print axioms zrep_rel
#print axioms zJ_indep
end FH.W14.Rel
