/-
FH.PE_C3S: **(c) of Lemma A.7: `C3S` is proved** (`C3S_of`), so (A20) for `0 ≤ g`, `|s| ≤ 1/2` (`A7S3_all`) and the exact trace of the starting family (`exact_all`) hold without a named premise.
"Each marked configuration is the disjoint union of its connected pieces": components (FH.PE_Cfg), times and `1/n!` (FH.PE_Msr, FH.PE_Cnt), units and veto (`W20_fam`), signs (`sw_fam`). No axioms, no `sorry`.
-/
import FH.PE_Sgn
import FH.PE_Cnt
import FH.PD_B3
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FHG
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
/-- a configuration with a letter that is not connected has weight 0 -/
lemma sw_conn (y : C.Fld) (ω : (𝐘).Ω) (h : swF b ε P hor d J y ω ≠ 0) (k : Fin ω.1.1) : CnX (nbS d) ((𝐘).X (ω.1.2.1 k).1) := by
  have h1 := right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) k (Finset.mem_univ _))
  rcases let_conn (D := D) (d := d) ε hor (ω.1.2.1 k).1 with c | c
  · exfalso; apply right_ne_zero_of_mul h1; rw [c]; unfold sit; rw [Matrix.mul_zero, Matrix.zero_mul]; rfl
  · exact c
lemma cadj_symm (a c : Sl d × Fin J) (h : cadj (nbS d) J true a c) : cadj (nbS d) J true c a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2 | ⟨h3, h2 | h2⟩⟩
  · exact .inl ⟨h1.symm, nbS_symm h2⟩
  · exact .inr ⟨h1.symm, .inr (.inl h2)⟩
  · exact .inr ⟨h1.symm, .inl h2⟩
  · exact .inr ⟨h1.symm, .inr (.inr ⟨h3, .inr h2⟩)⟩
  · exact .inr ⟨h1.symm, .inr (.inr ⟨h3, .inl h2⟩)⟩
/-- the integrand of one configuration -/
def Fi (g : ℝ) (y : C.Fld) (ω : (𝐘).Ω) : ℂ := swF b ε P hor d J y ω * W20 b ε P hor d J g y (fun _ : Fin 1 => ω)
abbrev VF (Z : Finset (Sl d × Fin J)) : Set (𝐘).Ω := {ω | Valid true ω ∧ foot 1 J ω = Z}
/-- one family -/
theorem fam_int (hD : D.Good) (g : ℝ) (y : C.Fld) {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z)
    (hm : AEStronglyMeasurable (Fi b ε P hor d J g y) (((𝐘).ref J).restrict {ω | Valid true ω})) :
    ∫ ω, (∏ i, swF b ε P hor d J y (ω i)) * W20 b ε P hor d J g y ω ∂(Measure.pi fun i => ((𝐘).ref J).restrict (VF b ε hor d J (Z i))) = ∫ ω in VF b ε hor d J (Finset.univ.biUnion Z), Fi b ε P hor d J g y ω ∂(𝐘).ref J := by
  have hJ : 0 < J := NeZero.pos J
  have sub : ∀ Z : Finset (Sl d × Fin J), SS (nbS d) Z ⊆ VF b ε hor d J Z := fun Z ω h => h.2.1
  have mV : ∀ Z : Finset (Sl d × Fin J), MeasurableSet (VF b ε hor d J Z) := fun Z => FH.PC.foot_meas J Z
  have mS : ∀ Z : Finset (Sl d × Fin J), MeasurableSet (SS (Y := 𝐘) (nbS d) Z) := fun Z => SS_meas Z
  have e2 : ∫ ω in VF b ε hor d J (Finset.univ.biUnion Z), Fi b ε P hor d J g y ω ∂(𝐘).ref J = ∫ ω in SS (nbS d) (Finset.univ.biUnion Z), Fi b ε P hor d J g y ω ∂(𝐘).ref J := by
    refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (mV _).nullMeasurableSet (sub _) ((FH.PC.ref_simp 𝐘 (J:ℝ)).mono fun ω hω h => ?_)
    by_contra c; exact h.2 ⟨hω, h.1, fun k => sw_conn b ε P hor d J y ω (left_ne_zero_of_mul c) k⟩
  rw [e2, shuffle hJ hZ (Ψ := fun ω => (∏ i, swF b ε P hor d J y (ω i)) * W20 b ε P hor d J g y ω) (hm.mono_measure (Measure.restrict_mono (fun ω h => h.2.1.1) le_rfl))
    fun ω h => by dsimp only; rw [← sw_fam b ε P hor d J hD hZ y h, W20_fam b ε P hor d J hZ g y h]; rfl]
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
  refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (MeasurableSet.univ_pi fun i => mV _).nullMeasurableSet (Set.pi_mono fun i _ => sub _) ?_
  have sm : ∀ᵐ ω ∂(Measure.pi fun _ : Fin N => (𝐘).ref J), ∀ i, (ω i).2 ∈ Simp (ω i).1.1 J := by
    rw [ae_all_iff]; intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (𝐘).ref J) i).ae (FH.PC.ref_simp 𝐘 (J:ℝ))
  filter_upwards [sm] with ω hω h
  by_contra c
  have c := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul c)
  exact h.2 fun i _ => ⟨hω i, h.1 i trivial, fun k => sw_conn b ε P hor d J y (ω i) (c i (Finset.mem_univ i)) k⟩
/-- the integrand is integrable on the valid configurations -/
lemma Fi_int (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (h3 : FH.PD.B3S b ε P hor d J g) (y : FHG.Fld) (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    IntegrableOn (Fi b ε P hor d J g (FH.W.cx y)) {ω | Valid true ω} ((𝐘).ref J) := by
  classical
  rw [← integrable_indicator_iff (FH.PD.val_meas b ε hor d)]
  refine (((FH.PD.zexp_marked hD b ε hor d P J hε hev hd hτ y hy g).1.const_mul ((Real.exp (-(y.v * P.ν * FHG.tvol d J)) : ℝ) : ℂ)).congr ?_)
  refine (FH.PC.ref_simp 𝐘 (J:ℝ)).mono fun ω hω => ?_
  dsimp only; unfold FH.PD.Ia
  by_cases v : Valid true ω
  · rw [if_pos v, Set.indicator_of_mem (show ω ∈ {ω : (𝐘).Ω | Valid true ω} from v)]; unfold Fi; rw [h3 y hy hs ω v hω]; ring
  · rw [if_neg v, Set.indicator_of_notMem (show ω ∉ {ω : (𝐘).Ω | Valid true ω} from v), mul_zero]
/-- **(c) of Lemma A.7** -/
theorem C3S_of (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) : FH.PD.C3S b ε P hor d J g := by
  classical
  intro y hy hs
  have h3 : FH.PD.B3S b ε P hor d J g := FH.PD.B3S_of b ε P hor d J hD hev hd hτ hg
  have int := Fi_int b ε P hor d J hD hε hev hd hτ h3 y hy hs
  let t : Finset (Sl d × Fin J) → ℂ := fun Z => ∫ ω in VF b ε hor d J Z, Fi b ε P hor d J g (FH.W.cx y) ω ∂(𝐘).ref J
  have L : ∫ ω in {ω : (𝐘).Ω | Valid true ω}, Fi b ε P hor d J g (FH.W.cx y) ω ∂(𝐘).ref J = ∑ Z, t Z := by
    have e : {ω : (𝐘).Ω | Valid true ω} = ⋃ Z : Finset (Sl d × Fin J), VF b ε hor d J Z := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [e]; exact integral_iUnion_fintype (fun Z => FH.PC.foot_meas J Z) (fun Z Z' n => Set.disjoint_left.2 fun ω h h' => n (h.2.symm.trans h'.2)) fun Z => int.mono_set fun ω h => h.1
  refine L.trans ((fam_count (cadj_symm d J) t).symm.trans ?_)
  unfold Mid
  refine tsum_congr fun n => congrArg _ (tsum_congr fun Z => ?_)
  by_cases p : Pairwise fun i j => Apart d J (Z i).1 (Z j).1
  · rw [if_pos (show Pairwise fun i j => Apa (cadj (nbS d) J true) (Z i).1 (Z j).1 from p), if_pos p, mul_one]
    refine Eq.trans ?_ (fam_int b ε P hor d J hD g (FH.W.cx y) (Z := fun i => (Z i).1) (fun i j n => p n) int.aestronglyMeasurable).symm
    show t _ = t _; congr 1; ext c; simp only [Finset.mem_biUnion]
  · rw [if_neg (show ¬ Pairwise fun i j => Apa (cadj (nbS d) J true) (Z i).1 (Z j).1 from p), if_neg p]
/-- **(A20)** for `0 ≤ g`, `|s| ≤ 1/2` -/
theorem A7S3_all (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) : FH.PD.A7S3 b ε P hor d J g :=
  FH.PD.A7S3_of b ε P hor d J hD hε hev hd hτ (FH.PD.B3S_of b ε P hor d J hD hev hd hτ hg) (C3S_of b ε P hor d J hD hε hev hd hτ hg)
/-- **the exact trace of the starting family**, no named premise -/
theorem exact_all (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {κ g : ℝ} (hg : 0 ≤ g) {y : FHG.Fld} (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    Zrep (Pot.zero _) (F0B b ε P hor d J κ g) (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) :=
  FH.PD.exact_of3 b ε P hor d J hD hε hd (A7S3_all b ε P hor d J hD hε hev hd hτ hg) hy hs
end
end FH.PE
#print axioms FH.PE.C3S_of
#print axioms FH.PE.A7S3_all
#print axioms FH.PE.exact_all
