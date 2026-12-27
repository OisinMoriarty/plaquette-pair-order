/-
FH.W16_Inst. The letters of the word expansion fit the model (`letters`), and **`W14.Final.StageP`** (`stageP`). No axioms, no `sorry`.
-/
import FH.W16_CW
import FH.W15_Model
import FH.W14_Final
import FH.PH_A11
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory FH.AR FH.HI FH.HR FH.HX FH.P FH.PA FH.PB FH.PD FH.C86Z FH.C86Z.Physical
noncomputable section
namespace FH.W16
open Classical FH.V84Z FH.C FH.W13 FH.W14
theorem gen_two (D : Local) (ε μ : ℝ) (hor : Bool) (d : ℕ) [NeZero d] (h4 : 4 ≤ d) : Gen D ε μ (FHG.tor d) (FH.HY.ys 0 hor) 0 = -opS d (two (Hmu D d ε μ)) := by
  cases d with
  | zero => omega
  | succ n =>
    have k : FH.P.KP D ε μ (FHG.tor (n+1)) (FH.HY.ys 0 hor) 0 = -(Hmu D (n+1) ε μ) := FH.HY.KP_tor D ε μ 0 hor n (by omega)
    show _ = -two (Hmu D (n+1) ε μ)
    unfold Gen
    have s0 : ((FH.HY.ys 0 hor).s : ℂ) = 0 := by show ((0:ℝ):ℂ) = 0; simp
    rw [k, s0, zero_smul, add_zero]
    show two (-(Hmu D (n+1) ε μ)) = -two (Hmu D (n+1) ε μ)
    unfold two l1 l2; ext a c
    simp only [Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply]; ring
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d] {E : Type} [Fintype E]
lemma fy_zero (l : Lt (FHG.tor d)) : ((if Lt.src l = 0 then 1 else ((0:ℝ):ℂ)) * Lt.fy (FH.W.cx (FH.HY.ys 0 hor)) l) = if l.skew = true ∨ Lt.src l ≠ 0 then 0 else 1 := by
  rw [FH.HY.ys_cx]; unfold Lt.fy
  by_cases c : Lt.src l = 0 <;> by_cases s : l.skew = true <;> simp [c, s, FH.HY.e3]
theorem sum_split {f : Itm b ε hor d → ℂ} {x : ℂ} (β α : Sl d → b.Λ) (hf : ∀ v : (Ysy b ε hor d).V, W14.vtx b ε hor d v.1 β α ≠ v → f (.inr v) = 0)
    (h : HasSum (fun l : Lt (FHG.tor d) => f (.inr (W14.vtx b ε hor d l β α))) x) : HasSum f ((∑ e : EvT d, f (.inl e)) + x) := by
  refine HasSum.sum (hasSum_fintype _) ?_
  have inj : Function.Injective fun l : Lt (FHG.tor d) => W14.vtx b ε hor d l β α := fun l l' h => congrArg Prod.fst h
  exact (inj.hasSum_iff fun v hv => hf v fun h => hv ⟨v.1, h⟩).1 h
theorem letters {μ B : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}
    (h : FH.W14.Reduce.Data b ε μ P hor d ρ τ O B) : FH.W15.Letters b ε μ P hor d ρ τ O fun i => 1 + |B| * (1 + W18.dgI b ε hor d i) where
  ym β α := by
    obtain rfl := h.mu
    have hB := hB0 (hD := h.good) b ε hor d (FH.HY.ys 0 hor) 0 h.eps h.four rfl P.μ β α
    have s := sum_split b ε hor d (f := fun l => w0W b ε hor d l * matW b ε P hor d l β α) β α
      (fun v hv => by show _ * matW b ε P hor d (.inr v) β α = 0; rw [W18.mat_ne b ε P hor d β α v hv, mul_zero])
      (hB.congr_fun fun l => by
        show w0W b ε hor d (.inr _) * matW b ε P hor d (.inr _) β α = ((D.τ : ℂ) * _) * sit b (FHG.tor d) _ β α
        rw [W18.mat_vtx, fy_zero]
        show (if l.skew = true ∨ Lt.src l ≠ 0 then (0:ℂ) else 1) * _ = _
        ring)
    refine (congrArg (HasSum _) ?_).mp s
    have g := congrFun (congrFun (Gor_ev b (d := d) h.good h.even h.four P h.tau (FH.HY.ys 0 hor) 0) β) α
    have dg := congrFun (congrFun (Dg_split b ε hor d h.good P.μ (FH.HY.ys 0 hor) 0) β) α
    have ng : sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) (FH.HY.ys 0 hor) 0) β α = -sit b (FHG.tor d) (opS d (two (Hmu D d ε P.μ))) β α := by
      rw [gen_two D ε P.μ hor d h.four]; unfold sit; rw [Matrix.mul_neg, Matrix.neg_mul]; rfl
    have aeq : ∀ α : Sl d → b.Λ, aL b P.μ (FH.HY.ys 0 hor) α = aL b P.μ FHG.Fld.zero α := fun _ => rfl
    have req : ∀ η, rf b ε d P.μ (FH.HY.ys 0 hor) η = rf b ε d P.μ FHG.Fld.zero η := fun _ => rfl
    have rte : ∀ e : EvT d, rt P 0 (FH.HY.ys 0 hor) e.1 = rt P 0 FHG.Fld.zero e.1 := fun e => by
      have a1 : dsp (FH.HY.ys 0 hor) e.1 = dsp FHG.Fld.zero e.1 := by cases e.1 <;> rfl
      show amplitude P 0 e.1 * Real.exp (dsp (FH.HY.ys 0 hor) e.1) * (1 + 0 * _) = amplitude P 0 e.1 * Real.exp (dsp FHG.Fld.zero e.1) * (1 + 0 * _)
      rw [a1, zero_mul, zero_mul]
    have S1 : (∑ e : EvT d, w0W b ε hor d (.inl e) * matW b ε P hor d (.inl e) β α) = evB (fun e : EvT d => stL b (Sum.inl e : Ac d)) (fun e => rt P 0 (FH.HY.ys 0 hor) e.1) β α := by
      unfold evB; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only; rw [rte]; show (1:ℂ) * (if _ then _ else _) = _; rw [one_mul]; split_ifs <;> simp
    rw [S1]
    have hx : B0 b ε d (FH.HY.ys 0 hor) 0 P.μ β α = (D.τ : ℂ) * sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) (FH.HY.ys 0 hor) 0) β α - ((D.τ : ℂ) • (Dg b ε P.μ (FHG.tor d) (FH.HY.ys 0 hor) + Og b (FHG.tor d) (FH.HY.ys 0 hor) 0)) β α := by
      unfold B0; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [hx, dg, Matrix.add_apply, g, ng]
    by_cases q : β = α
    · subst q
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      rw [aeq, req]; unfold diW; push_cast; ring
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, diagonal_apply_ne _ q, smul_eq_mul]; ring
  om r e β α := by
    have t := h.tied r e β α
    show HasSum _ ((D.τ : ℂ) * sit b (FHG.tor d) (opS d (O (D.τ * r) e)) β α)
    rw [t]; unfold genW
    have sm : Summable fun l : Lt (FHG.tor d) => (D.τ : ℂ) * sit b (FHG.tor d) (l.mat D ε hor) β α * τ r (W14.vtx b ε hor d l β α) e := by
      have inj : Function.Injective fun l : Lt (FHG.tor d) => (.inr (W14.vtx b ε hor d l β α) : Itm b ε hor d) := fun l l' h => congrArg Prod.fst (Sum.inr.inj h)
      refine Summable.of_norm_bounded ((W18.mat_sum b ε P hor d h.good h.eps h.four (abs_nonneg B) β α).comp_injective inj) fun l => ?_
      show _ ≤ (1 + |B| * (1 + (l.deg : ℝ))) * ‖matW b ε P hor d (.inr (W14.vtx b ε hor d l β α)) β α‖
      rw [W18.mat_vtx, norm_mul _ (τ r _ e), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (Finset.single_le_sum (f := fun e => ‖τ r (W14.vtx b ε hor d l β α) e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)).trans ((h.vert r _).trans ?_)
      show B * (1 + (l.deg : ℝ)) ≤ _
      have := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity : (0:ℝ) ≤ 1 + (l.deg : ℝ)); linarith
    have s := sum_split b ε hor d (f := fun l => slW b ε hor d ρ τ r l e * matW b ε P hor d l β α) β α
      (fun v hv => by show _ * matW b ε P hor d (.inr v) β α = 0; rw [W18.mat_ne b ε P hor d β α v hv, mul_zero])
      (sm.hasSum.congr_fun fun l => by
        show slW b ε hor d ρ τ r (.inr _) e * matW b ε P hor d (.inr _) β α = _
        rw [W18.mat_vtx]; exact mul_comm _ _)
    convert s using 2
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = ρ r (.inl a) e * (if _ then _ else _)
    split_ifs
    · exact mul_comm _ _
    · exact (mul_zero _).symm
  cm l e := by
    cases l with
    | inl a => exact h.ordm _ e
    | inr v => exact h.vertm v e
  wb l := by
    have n := W18.dgI_nn b ε hor d l
    have : ‖w0W b ε hor d l‖ ≤ 1 := by
      cases l with
      | inl _ => exact norm_one.le
      | inr v => unfold w0W; dsimp only; split_ifs <;> simp
    have : 0 ≤ |B| * (1 + W18.dgI b ε hor d l) := by positivity
    linarith
  cb r l e := by
    cases l with
    | inl a =>
      refine (Finset.single_le_sum (f := fun e => ‖ρ r (.inl a) e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)).trans ((h.ord r _).trans ?_)
      show B ≤ 1 + |B| * (1 + 0); have := le_abs_self B; linarith
    | inr v =>
      refine (Finset.single_le_sum (f := fun e => ‖τ r v e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)).trans ((h.vert r v).trans ?_)
      show B * (1 + (v.1.deg : ℝ)) ≤ 1 + |B| * (1 + (v.1.deg : ℝ))
      have := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity : (0:ℝ) ≤ 1 + (v.1.deg : ℝ)); linarith
  sm β α := W18.mat_sum b ε P hor d h.good h.eps h.four (abs_nonneg B) β α
/-- **the path expansion with probes**: `StageP` -/
theorem stageP (D : Local) (c : Cst) (R₀ : ℝ) : FH.W14.Final.StageP D c R₀ := by
  intro b ε μ P hor d J _ _ S E _ _ ρ τ O B h hn u hu
  have w := conf_word (J := J) (u := u) h hn hu
  exact (FH.W15.zex_pathW b d h.good hu h.op (letters b ε P hor d h)).trans (w.2.symm.trans (W18.lists_conf_data b ε P hor d J ρ τ u h c R₀ hu w.1).symm)
end FH.W16
#print axioms FH.W16.stageP
