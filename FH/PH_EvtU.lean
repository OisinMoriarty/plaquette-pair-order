/-
FH.PH_EvtU: **(A20) with the spin field**: `Tr exp(τJ (Gen + u S^tot)) = MidU u` = the sum over families of FH.PB_A7 with the factor `∏ Θ_u(ω_i)` (`A7U`), real `u` of any size, real fields `y`, `g ≥ 0`, `|s| ≤ 1/2`.
The event expansion of FH.PD_Evt is repeated with the rate `rf - τ u ∑ S_x` of the failed labels ("The field therefore inserts `exp(u∫∑ S_x)`"); the splitting is that of FH.PE_C3S. No axioms, no `sorry`.
-/
import FH.PH_Th
open MeasureTheory Matrix FH.AR FH.HI FH.HR FH.HX FH.PA FH.P FH.HX.Pm FH.PD FH.PB FH.PE
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PH
section
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] (P : Params) (J : ℕ) [NeZero J] (y : FHG.Fld) (g u : ℝ)
local notation "𝐘" => Ysy b ε hor d
/-- the diagonal of the field -/
def dgS : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ := diagonal fun α => ((∑ x, (spL b (α x) : ℝ) : ℝ) : ℂ)
def A0u (μ : ℝ) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ := A0 b ε d y g μ + ((D.τ * u : ℝ) : ℂ) • dgS b d
/-- rate of the failed labels with the field -/
def rfu (μ : ℝ) (η : Sl d → Option b.Λ) : ℝ := rf b ε d μ y η - D.τ * u * spS' b d η
include hD in
lemma dgS_mk : dgS b d = diagonal fun α : Sl d → b.Λ => ((spS' b d (mk (Y := 𝐘) α) : ℝ) : ℂ) := by
  unfold dgS spS'; congr 1; funext α; congr 1
  exact Finset.sum_congr rfl fun x _ => (sp_mask b ε hor d hD (α x)).symm
include hD in
lemma hVu (hev : Even d) (hd : 4 ≤ d) (μ : ℝ) (s : ℝ) (β α : Sl d → b.Λ) : E ((s:ℂ) • A0u b ε d y g u μ) β α = (Real.exp (-(s * rfu b ε d y u μ (mk (Y := 𝐘) α))) : ℂ) * Vor b d μ y g s β α := by
  have e : (s:ℂ) • A0u b ε d y g u μ = (s:ℂ) • Gor b d μ y g + (s:ℂ) • -(diagonal fun α : Sl d → b.Λ => (rfu b ε d y u μ (mk (Y := 𝐘) α) : ℂ)) := by
    have : A0u b ε d y g u μ = Gor b d μ y g + -(diagonal fun α : Sl d → b.Λ => (rfu b ε d y u μ (mk (Y := 𝐘) α) : ℂ)) := by
      unfold A0u A0; rw [Dg_split b ε hor d hD, dgS_mk hD b ε hor d, add_assoc]; congr 1
      ext β α; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : β = α
      · subst h; simp only [diagonal_apply_eq]; unfold rfu; push_cast; ring
      · simp only [diagonal_apply_ne _ h]; ring
    rw [this, smul_add]
  have cm : Commute ((s:ℂ) • Gor b d μ y g) ((s:ℂ) • -(diagonal fun α : Sl d → b.Λ => (rfu b ε d y u μ (mk (Y := 𝐘) α) : ℂ))) :=
    (((Gor_Bk hD b ε hor d hev hd μ y g).comm fun η => (rfu b ε d y u μ η : ℂ)).neg_right.smul_right _).smul_left _
  rw [e, FH.PD.E_add cm, FH.PD.E_diag, mul_diagonal, mul_comm]; rfl
open Classical in
def IaU (ω : (𝐘).Ω) : ℂ := Ia b ε hor d P J y g ω * (ThU b ε hor d J u ω : ℂ)
include hD in
lemma Tw_IaU (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (ω : (𝐘).Ω) (hω : ω.2 ∈ Simp ω.1.1 J) :
    Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0u b ε d y g u P.μ)) (Mfy b ε hor d y g) J ω = IaU b ε hor d P J y g u ω := by
  classical
  rw [Tw_eq (Y := 𝐘) (r := rfu b ε d y u P.μ) (hk0 hD b ε hor d y g hev hd P.μ) (hVu hD b ε hor d y g u hev hd P.μ) (h190 hD b ε hor d y g) (Nat.cast_nonneg _) ω hω]
  unfold IaU Ia
  by_cases v : Valid true ω
  swap
  · rw [if_neg v, if_neg v, zero_mul]
  have i1 := FH.PC.A8.nf_ii (Y := 𝐘) ω.1.2.1 ω.1.2.2 ω.2 (fun η => rf b ε d P.μ y η) 0 J
  have i2 := FH.PC.A8.nf_ii (Y := 𝐘) ω.1.2.1 ω.1.2.2 ω.2 (fun η => D.τ * u * spS' b d η) 0 J
  have sp : (Real.exp (-∫ s in (0:ℝ)..J, rfu b ε d y u P.μ (stt ω s)) : ℂ) = (Real.exp (-∫ s in (0:ℝ)..J, rf b ε d P.μ y (stt ω s)) : ℂ) * (ThU b ε hor d J u ω : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; unfold ThU Iu; rw [← Real.exp_add]; congr 1
    have : (∫ s in (0:ℝ)..J, rfu b ε d y u P.μ (stt ω s)) = (∫ s in (0:ℝ)..J, rf b ε d P.μ y (stt ω s)) - ∫ s in (0:ℝ)..J, D.τ * u * spS' b d (stt ω s) := intervalIntegral.integral_sub i1 i2
    rw [this, intervalIntegral.integral_const_mul]; ring
  rw [if_pos v, if_pos v, prodM, sp, dec_exp b ε hor d P J hτ y ω v]; unfold swF; ring
include hD in
/-- **the event expansion in the spin field** -/
theorem evU (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (hy : y.hor = hor) :
    Integrable (IaU b ε hor d P J y g u) ((𝐘).ref J) ∧
    ∫ ω, IaU b ε hor d P J y g u ω ∂(𝐘).ref J = (E (((D.τ * J : ℝ) : ℂ) • (Gen D ε P.μ (FHG.tor d) y g + (u:ℂ) • two (spS (FHG.tor d).V)))).trace := by
  classical
  have hX : FH.A.IsExp (((J:ℝ):ℂ) • (A0u b ε d y g u P.μ + B0 b ε d y g P.μ)) (E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g + (u:ℂ) • two (spS (FHG.tor d).V)))) := by
    have s1 : sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g + (u:ℂ) • two (spS (FHG.tor d).V)) = (show Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ from sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g)) + (u:ℂ) • dgS b d := by
      have : dgS b d = sit b (FHG.tor d) (two (spS (FHG.tor d).V)) := (sit_S b (FHG.tor d)).symm
      rw [this]; show _ = sit b (FHG.tor d) _ + (u:ℂ) • sit b (FHG.tor d) _; unfold sit; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have : ((J:ℝ):ℂ) • (A0u b ε d y g u P.μ + B0 b ε d y g P.μ) = ((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g + (u:ℂ) • two (spS (FHG.tor d).V)) := by
      rw [s1]; unfold A0u A0 B0
      have : ∀ A B C S : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ, (D.τ:ℂ) • (A + B) + ((D.τ * u : ℝ) : ℂ) • S + (D.τ:ℂ) • (C - A - B) = (D.τ : ℂ) • (C + (u:ℂ) • S) := fun A B C S => by push_cast; module
      rw [this, smul_smul]; push_cast; rw [mul_comm (J:ℂ)]
    rw [this]; exact isE _
  obtain ⟨h1, h2⟩ := tr_abs b ε hor d (V := fun s => E ((s:ℂ) • A0u b ε d y g u P.μ)) (Mf := Mfy b ε hor d y g) (t := (J:ℝ)) (fun s => isE _) (h00 hD b ε hor d y g) (t1 hD b ε hor d y g P.μ hε hd hy) (hB0 hD b ε hor d y g hε hd hy P.μ) (Nat.cast_nonneg J) hX
  have ae : ∀ᵐ ω ∂(𝐘).ref J, Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0u b ε d y g u P.μ)) (Mfy b ε hor d y g) J ω = IaU b ε hor d P J y g u ω := by
    filter_upwards [FH.PC.ref_simp 𝐘 (J:ℝ)] with ω hω using Tw_IaU hD b ε hor d P J y g u hev hd hτ ω hω
  refine ⟨h1.congr ae, ?_⟩
  rw [← integral_congr_ae ae, h2]
  have t : ∀ N : M2 (FHG.tor d), (E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) N)).trace = (E (((D.τ * J : ℝ) : ℂ) • N)).trace := fun N => by
    have : ((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) N = Um b _ * (((D.τ * J : ℝ) : ℂ) • N) * (Um b _)ᴴ := by unfold sit; rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [this]; exact tr_unit (Um1 b _) (Um2 b _) _
  exact (E_inst _ _ _ _ _).trans (t _)
end
open FH.C
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
open Classical in
/-- right side of (A20) with `𝗐` multiplied by `Θ_u` -/
def MidU (u g : ℝ) (y : C.Fld) : ℂ := ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' Z : Fin n → CZ d J, if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
  ∫ ω, (∏ i, swF b ε P hor d J y (ω i) * (ThU b ε hor d J u (ω i) : ℂ)) * W20 b ε P hor d J g y ω ∂Measure.pi fun i => ((𝐘).ref (J * 1)).restrict {ω | Valid true ω ∧ foot 1 J ω = (Z i).1} else 0
def FiU (u g : ℝ) (y : C.Fld) (ω : (𝐘).Ω) : ℂ := Fi b ε P hor d J g y ω * (ThU b ε hor d J u ω : ℂ)
theorem fam_intU (hD : D.Good) (u g : ℝ) (y : C.Fld) {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z)
    (hm : AEStronglyMeasurable (FiU b ε P hor d J u g y) (((𝐘).ref J).restrict {ω | Valid true ω})) :
    ∫ ω, (∏ i, swF b ε P hor d J y (ω i) * (ThU b ε hor d J u (ω i) : ℂ)) * W20 b ε P hor d J g y ω ∂(Measure.pi fun i => ((𝐘).ref J).restrict (VF b ε hor d J (Z i))) = ∫ ω in VF b ε hor d J (Finset.univ.biUnion Z), FiU b ε P hor d J u g y ω ∂(𝐘).ref J := by
  have hJ : 0 < J := NeZero.pos J
  have sub : ∀ Z : Finset (Sl d × Fin J), SS (nbS d) Z ⊆ VF b ε hor d J Z := fun Z ω h => h.2.1
  have mV : ∀ Z : Finset (Sl d × Fin J), MeasurableSet (VF b ε hor d J Z) := fun Z => FH.PC.foot_meas J Z
  have mS : ∀ Z : Finset (Sl d × Fin J), MeasurableSet (SS (Y := 𝐘) (nbS d) Z) := fun Z => SS_meas Z
  have e2 : ∫ ω in VF b ε hor d J (Finset.univ.biUnion Z), FiU b ε P hor d J u g y ω ∂(𝐘).ref J = ∫ ω in SS (nbS d) (Finset.univ.biUnion Z), FiU b ε P hor d J u g y ω ∂(𝐘).ref J := by
    refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (mV _).nullMeasurableSet (sub _) ((FH.PC.ref_simp 𝐘 (J:ℝ)).mono fun ω hω h => ?_)
    by_contra c; exact h.2 ⟨hω, h.1, fun k => sw_conn b ε P hor d J y ω (left_ne_zero_of_mul (left_ne_zero_of_mul c)) k⟩
  rw [e2, shuffle hJ hZ (Ψ := fun ω => (∏ i, swF b ε P hor d J y (ω i) * (ThU b ε hor d J u (ω i) : ℂ)) * W20 b ε P hor d J g y ω) (hm.mono_measure (Measure.restrict_mono (fun ω h => h.2.1.1) le_rfl))
    fun ω h => by
      dsimp only; rw [Finset.prod_mul_distrib, ← sw_fam b ε P hor d J hD hZ y h, W20_fam b ε P hor d J hZ g y h, ← Complex.ofReal_prod, ← ThU_fam b ε hor d J hZ u h]
      unfold FiU Fi; ring]
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
  refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (MeasurableSet.univ_pi fun i => mV _).nullMeasurableSet (Set.pi_mono fun i _ => sub _) ?_
  have sm : ∀ᵐ ω ∂(Measure.pi fun _ : Fin N => (𝐘).ref J), ∀ i, (ω i).2 ∈ Simp (ω i).1.1 J := by
    rw [ae_all_iff]; intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (𝐘).ref J) i).ae (FH.PC.ref_simp 𝐘 (J:ℝ))
  filter_upwards [sm] with ω hω h
  by_contra c
  have c := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul c)
  exact h.2 fun i _ => ⟨hω i, h.1 i trivial, fun k => sw_conn b ε P hor d J y (ω i) (left_ne_zero_of_mul (c i (Finset.mem_univ i))) k⟩
/-- on valid configurations the integrand of the event expansion is `Fi · Θ_u` -/
lemma FiU_eq (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) (u : ℝ) (y : FHG.Fld) (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) (ω : (𝐘).Ω) (hω : ω.2 ∈ Simp ω.1.1 J) :
    (Real.exp (-(y.v * P.ν * FHG.tvol d J)) : ℂ) * IaU b ε hor d P J y g u ω = {ω : (𝐘).Ω | Valid true ω}.indicator (FiU b ε P hor d J u g (FH.W.cx y)) ω := by
  classical
  unfold IaU FH.PD.Ia
  by_cases v : Valid true ω
  · rw [if_pos v, Set.indicator_of_mem (show ω ∈ {ω : (𝐘).Ω | Valid true ω} from v)]; unfold FiU Fi; rw [FH.PD.B3S_of b ε P hor d J hD hev hd hτ hg y hy hs ω v hω]; ring
  · rw [if_neg v, Set.indicator_of_notMem (show ω ∉ {ω : (𝐘).Ω | Valid true ω} from v), zero_mul, mul_zero]
/-- **(A20) in the spin field** -/
theorem A7U (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) (u : ℝ) (y : FHG.Fld) (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    MidU b ε P hor d J u g (FH.W.cx y) = (Real.exp (-(y.v * P.ν * FHG.tvol d J)) : ℂ) * (E (((D.τ * J : ℝ) : ℂ) • (Gen D ε P.μ (FHG.tor d) y g + (u:ℂ) • two (spS (FHG.tor d).V)))).trace := by
  classical
  obtain ⟨i0, i1⟩ := evU hD b ε hor d P J y g u hε hev hd hτ hy
  have ae := (FH.PC.ref_simp 𝐘 (J:ℝ)).mono fun ω hω => FiU_eq b ε P hor d J hD hev hd hτ hg u y hy hs ω hω
  have int : IntegrableOn (FiU b ε P hor d J u g (FH.W.cx y)) {ω | Valid true ω} ((𝐘).ref J) := by
    rw [← integrable_indicator_iff (FH.PD.val_meas b ε hor d)]
    exact (i0.const_mul _).congr ae
  rw [← i1, ← integral_const_mul, integral_congr_ae ae, integral_indicator (FH.PD.val_meas b ε hor d)]
  symm
  let t : Finset (Sl d × Fin J) → ℂ := fun Z => ∫ ω in VF b ε hor d J Z, FiU b ε P hor d J u g (FH.W.cx y) ω ∂(𝐘).ref J
  have L : ∫ ω in {ω : (𝐘).Ω | Valid true ω}, FiU b ε P hor d J u g (FH.W.cx y) ω ∂(𝐘).ref J = ∑ Z, t Z := by
    have e : {ω : (𝐘).Ω | Valid true ω} = ⋃ Z : Finset (Sl d × Fin J), VF b ε hor d J Z := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [e]; exact integral_iUnion_fintype (fun Z => FH.PC.foot_meas J Z) (fun Z Z' n => Set.disjoint_left.2 fun ω h h' => n (h.2.symm.trans h'.2)) fun Z => int.mono_set fun ω h => h.1
  refine L.trans ((fam_count (cadj_symm d J) t).symm.trans ?_)
  unfold MidU
  refine tsum_congr fun n => congrArg _ (tsum_congr fun Z => ?_)
  by_cases p : Pairwise fun i j => Apart d J (Z i).1 (Z j).1
  · rw [if_pos (show Pairwise fun i j => Apa (cadj (nbS d) J true) (Z i).1 (Z j).1 from p), if_pos p, mul_one]
    refine Eq.trans ?_ (fam_intU b ε P hor d J hD u g (FH.W.cx y) (Z := fun i => (Z i).1) (fun i j n => p n) int.aestronglyMeasurable).symm
    show t _ = t _; congr 1; ext c; simp only [Finset.mem_biUnion]
  · rw [if_neg (show ¬ Pairwise fun i j => Apa (cadj (nbS d) J true) (Z i).1 (Z j).1 from p), if_neg p]
end
end FH.PH
#print axioms FH.PH.evU
#print axioms FH.PH.A7U
