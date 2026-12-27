/-
FH.W18_Words. **`W16.TermInt` is proved** (`term_int`): every coefficient of the word term `WT α` is integrable over the words.
`wm_int`: a function on the words that is measurable on the fibres and bounded by `C ∏ κ(letter)` on ordered times is integrable if `κ` is summable.
`mat_sum`: `Σ_i (1 + B (1 + deg i)) ‖matW i β α‖ < ∞`, `deg` = 0 for ordinary events. No axioms, no `sorry`.
-/
import FH.W16_Term
import FH.W13_StartReg
import FH.W13_EffInt
import FH.PC_A25
open MeasureTheory FH.AR FH.HI FH.PA FH.PD FH.C86Z FH.C86Z.Physical FH.W13 FH.W16
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W18
open Classical
section gen
variable {A : Type}
theorem wm_int {κ : A → ℝ} (k0 : ∀ a, 0 ≤ κ a) (ks : Summable κ) {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) {f : Wd A → ℂ}
    (hm : ∀ c, Measurable fun u : Fin c.1 → ℝ => f ⟨c, u⟩) (hb : ∀ w : Wd A, w.2 ∈ Simp w.1.1 β → ‖f w‖ ≤ C * ∏ k, κ (w.1.2 k)) : Integrable f (WM A β) := by
  have mf : Measurable f := fun s hs => MeasurableSpace.measurableSet_iInf.2 fun c => hm c hs
  refine ⟨mf.aestronglyMeasurable, ?_⟩
  have ms : ∀ c : (Σ n : ℕ, Fin n → A), Measurable (Sigma.mk (β := fun c : (Σ n : ℕ, Fin n → A) => Fin c.1 → ℝ) c) := fun c _ hs => (MeasurableSpace.measurableSet_iInf.1 hs c : _)
  set S : ℝ≥0∞ := ∑' a, ENNReal.ofReal (κ a) with hS
  have S1 : S ≠ ⊤ := ks.tsum_ofReal_ne_top
  have fb : ∀ c : (Σ n : ℕ, Fin n → A), ∫⁻ w, ‖f w‖ₑ ∂(((volume : Measure (Fin c.1 → ℝ)).restrict (Simp c.1 β)).map (Sigma.mk c)) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (β ^ c.1 / c.1.factorial)) * ∏ k, ENNReal.ofReal (κ (c.2 k)) := fun c => by
    rw [lintegral_map mf.enorm (ms c)]
    have h1 : ∫⁻ u in Simp c.1 β, ‖f ⟨c, u⟩‖ₑ ≤ ∫⁻ u in Simp c.1 β, ENNReal.ofReal (C * ∏ k, κ (c.2 k)) := by
      refine setLIntegral_mono measurable_const fun u hu => ?_
      rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hb ⟨c, u⟩ hu)
    refine h1.trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul hC, ENNReal.ofReal_prod_of_nonneg fun k _ => k0 _]
    calc _ ≤ (ENNReal.ofReal C * ∏ k, ENNReal.ofReal (κ (c.2 k))) * ENNReal.ofReal (β ^ c.1 / c.1.factorial) := by gcongr; exact FH.PC.vol_Simp _ _ hβ
      _ = _ := by ring
  show ∫⁻ w, ‖f w‖ₑ ∂WM A β < ⊤
  unfold WM; rw [lintegral_sum_measure]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fb) (lt_top_iff_ne_top.2 ?_)
  rw [ENNReal.tsum_sigma']
  have inner : ∀ n : ℕ, ∑' x : Fin n → A, (ENNReal.ofReal C * ENNReal.ofReal (β ^ n / n.factorial)) * ∏ k, ENNReal.ofReal (κ (x k)) = ENNReal.ofReal C * ENNReal.ofReal ((β * S.toReal) ^ n / n.factorial) := fun n => by
    rw [ENNReal.tsum_mul_left, FH.BR.tsum_fin_prod (fun a => ENNReal.ofReal (κ a)) n, ← hS, mul_assoc]; congr 1
    rw [show (β * S.toReal) ^ n / n.factorial = β ^ n / n.factorial * S.toReal ^ n by rw [mul_pow]; ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal S1]
  rw [tsum_congr inner, ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Real.summable_pow_div_factorial _).tsum_ofReal_ne_top
variable {K X T E : Type} [Fintype K] [Fintype X] [Fintype T] [Fintype E]
theorem gap_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} {u : Fin n → ℝ} (h : u ∈ Simp n β) (j : Fin (n+1)) : |tR β u j - tL u j| ≤ β := by
  have a : 0 ≤ tR β u j ∧ tR β u j ≤ β := by unfold tR; split_ifs; exacts [⟨(h.1 _).1.le, (h.1 _).2.le⟩, ⟨hβ, le_rfl⟩]
  have b : 0 ≤ tL u j ∧ tL u j ≤ β := by unfold tL; split_ifs; exacts [⟨(h.1 _).1.le, (h.1 _).2.le⟩, ⟨le_rfl, hβ⟩]
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem wmat_le {β H : ℝ} (hβ : 0 ≤ β) {a : K → ℝ} (ha : ∀ k, |a k| ≤ H) {M : A → Matrix K K ℂ} {n : ℕ} (l : Fin n → A) {u : Fin n → ℝ} (h : u ∈ Simp n β) (γ : Fin (n+1) → K) :
    ‖wmat β a M l u γ‖ ≤ Real.exp (β * H) * ∏ j, (Real.exp (β * H) * ∑ p, ∑ q, ‖M (l j) p q‖) := by
  unfold wmat; rw [norm_mul, norm_prod, Finset.prod_mul_distrib, ← mul_assoc]
  refine mul_le_mul ?_ (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · rw [Complex.norm_exp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← Complex.ofReal_neg, Complex.ofReal_re]
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (β * H) fun j _ => ?_).trans (le_of_eq ?_)
    · rw [abs_mul]; exact mul_le_mul (gap_le hβ h j) (ha _) (abs_nonneg _) hβ
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  · exact (Finset.single_le_sum (f := fun q => ‖M (l j) (γ j.succ) q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun p => ∑ q, ‖M (l j) p q‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ _))
theorem wmat_meas (β : ℝ) (a : K → ℝ) (M : A → Matrix K K ℂ) {n : ℕ} (l : Fin n → A) (γ : Fin (n+1) → K) : Measurable fun u : Fin n → ℝ => wmat β a M l u γ := by
  unfold wmat
  refine (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ => Measurable.mul_const (Measurable.sub ?_ ?_) _)).neg).mul_const _
  · unfold tR; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  · unfold tL; split_ifs; exacts [measurable_pi_apply _, measurable_const]
theorem cnt_meas {n : ℕ} (g : Fin (n+1) → ℂ) (s : ℝ) : Measurable fun u : Fin n → ℝ => g (cnt u s) := by
  have h : Measurable fun u : Fin n → ℝ => Nt u s := (Nt_meas2 n).comp (measurable_id.prodMk measurable_const)
  let G : ℕ → ℂ := fun k => if h : k < n + 1 then g ⟨k, h⟩ else 0
  have e : (fun u : Fin n → ℝ => g (cnt u s)) = fun u => G (Nt u s) := funext fun u => by
    have q : G (Nt u s) = g ⟨Nt u s, (cnt u s).2⟩ := dif_pos (cnt u s).2
    exact q.symm
  rw [e]; exact (measurable_of_countable G).comp h
/-- mass of the factor of a letter -/
theorem event_mass (a : ℂ) (ha : ‖a‖ ≤ 1) (g : E → ℂ) : (eventJ (T := T) (X := X) a g 0).mass ≤ 1 + 4 * ∑ e, ‖g e‖ := by
  unfold eventJ
  refine (Jet.mass_add _ _).trans (add_le_add ?_ ?_)
  · rw [Jet.mass_base]; simpa using ha
  · refine (mass_linear _).trans (le_of_eq ?_)
    rw [Fintype.sum_sum_type]; simp [eventOnly]
theorem weight_mass {Q : ℝ} (f : T → X → ℂ) (hf : ∀ t x, ‖f t x‖ ≤ Q) :
    (FH.C86Z.weight (exposure (E := E) f) 0).mass ≤ Real.exp (4 * (Fintype.card T * (Fintype.card X * Q))) * ∑ n ∈ Finset.range 5, ‖(n.factorial : ℂ)⁻¹‖ * (4 * (Fintype.card T * (Fintype.card X * Q)))^n := by
  have h1 : (Jet.base 1 : Jet (Coord T X E)) = 1 := map_one Jet.scalar
  unfold FH.C86Z.weight
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, h1, one_mul]
  refine FH.W13.Phys.exp_mass ((mass_linear _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [Fintype.sum_sum_type]
  simp only [exposure, norm_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  refine (Finset.sum_le_card_nsmul _ _ (Fintype.card X * Q) fun t _ => ?_).trans (by rw [Finset.card_univ, nsmul_eq_mul])
  exact (Finset.sum_le_card_nsmul _ _ Q fun x _ => hf t x).trans (by rw [Finset.card_univ, nsmul_eq_mul])
end gen
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
/-- degree of a letter -/
def dgI : Itm b ε hor d → ℝ | .inl _ => 0 | .inr v => (v.1.deg : ℝ)
theorem dgI_nn (i : Itm b ε hor d) : 0 ≤ dgI b ε hor d i := by rcases i with i | v; exacts [le_rfl, Nat.cast_nonneg _]
theorem mat_ne (β α : Sl d → b.Λ) (v : (Ysy b ε hor d).V) (h : W14.vtx b ε hor d v.1 β α ≠ v) : matW b ε P hor d (.inr v) β α = 0 := if_neg h
theorem mat_vtx (β α : Sl d → b.Λ) (l : Lt (FHG.tor d)) : matW b ε P hor d (.inr (W14.vtx b ε hor d l β α)) β α = (D.τ : ℂ) * sit b (FHG.tor d) (l.mat D ε hor) β α := if_pos rfl
theorem sum_two {A B : Type} {f : A ⊕ B → ℝ} (h : Summable fun a => f (.inl a)) (h' : Summable fun b => f (.inr b)) : Summable f :=
  (h.hasSum.sum h'.hasSum).summable
theorem mat_sum_v (hD : D.Good) (hε : 0 < ε) (hd : 4 ≤ d) {B : ℝ} (hB : 0 ≤ B) (β α : Sl d → b.Λ) :
    Summable fun v : (Ysy b ε hor d).V => (1 + B * (1 + (v.1.deg : ℝ))) * ‖matW b ε P hor d (.inr v) β α‖ := by
  have inj : Function.Injective fun l : Lt (FHG.tor d) => W14.vtx b ε hor d l β α := fun l l' h => congrArg Prod.fst h
  refine (inj.summable_iff fun v hv => ?_).1 ?_
  · rw [mat_ne b ε P hor d β α v fun h => hv ⟨v.1, h⟩, norm_zero, mul_zero]
  · refine Summable.of_nonneg_of_le (fun l => by dsimp only [Function.comp]; positivity) (fun l => ?_) ((FH.PC.mat_summable b hD hε hor hd 1 β α).mul_left ((1 + B) * |D.τ|))
    show (1 + B * (1 + (l.deg : ℝ))) * ‖matW b ε P hor d (.inr (W14.vtx b ε hor d l β α)) β α‖ ≤ _
    rw [mat_vtx, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    have e : 1 + (l.deg : ℝ) ≤ Real.exp l.deg := by linarith [Real.add_one_le_exp (l.deg : ℝ)]
    have n0 : (0:ℝ) ≤ l.deg := Nat.cast_nonneg _
    have e2 : 1 + B * (1 + (l.deg : ℝ)) ≤ (1 + B) * Real.exp l.deg := by nlinarith
    calc _ ≤ ((1 + B) * Real.exp l.deg) * (|D.τ| * ‖sit b (FHG.tor d) (l.mat D ε hor) β α‖) := by gcongr
      _ = _ := by ring
/-- **the letters are summable with their probe bound** -/
theorem mat_sum (hD : D.Good) (hε : 0 < ε) (hd : 4 ≤ d) {B : ℝ} (hB : 0 ≤ B) (β α : Sl d → b.Λ) :
    Summable fun i : Itm b ε hor d => (1 + B * (1 + dgI b ε hor d i)) * ‖matW b ε P hor d i β α‖ := by
  have hr := mat_sum_v b ε P hor d hD hε hd hB β α
  have hl : Summable fun e : EvT d => (1 + B * (1 + dgI b ε hor d (.inl e))) * ‖matW b ε P hor d (.inl e) β α‖ := Summable.of_finite
  exact sum_two hl hr
variable (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ)
/-- **`W16.TermInt`**; no condition on the readout times -/
theorem term_int' (hD : D.Good) (hε : 0 < ε) (hd : 4 ≤ d) {B : ℝ} (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hom : ∀ a e, Measurable fun s => ρ s a e)
    (hv : ∀ s v, ∑ e, ‖τ s v e‖ ≤ B * (1 + (v.1.deg : ℝ))) (hvm : ∀ v e, Measurable fun s => τ s v e) : W16.TermInt b ε P hor d J ρ τ u := by
  intro α s
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have B0 : 0 ≤ max B 0 := le_max_right _ _
  obtain ⟨H, hH⟩ := (Set.finite_range fun k : Sl d → b.Λ => |diW b ε P hor d k|).bddAbove
  have hH : ∀ k, |diW b ε P hor d k| ≤ H := fun k => hH ⟨k, rfl⟩
  set Q : ℝ := 4 * (Fintype.card T * (Fintype.card (Pl d) * 6)) with hQ
  set W : ℝ := Real.exp Q * ∑ n ∈ Finset.range 5, ‖(n.factorial : ℂ)⁻¹‖ * Q^n with hW
  have Q0 : 0 ≤ Q := by positivity
  have W0 : 0 ≤ W := by positivity
  let N : ℝ := Fintype.card (Sl d → b.Λ)
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  let g : Itm b ε hor d → ℝ := fun i => 1 + (4 * max B 0) * (1 + dgI b ε hor d i)
  have g0 : ∀ i, 0 ≤ g i := fun i => by have := dgI_nn b ε hor d i; positivity
  let κ : Itm b ε hor d → ℝ := fun i => N * Real.exp (J * H) * ∑ p, ∑ q, g i * ‖matW b ε P hor d i p q‖
  have k0 : ∀ i, 0 ≤ κ i := fun i => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (g0 i) (norm_nonneg _))
  have ks : Summable κ := (summable_sum fun p _ => summable_sum fun q _ => mat_sum b ε P hor d hD hε hd (by positivity) p q).mul_left _
  have sl : ∀ s i, ‖w0W b ε hor d i‖ ≤ 1 ∧ 4 * ∑ e, ‖slW b ε hor d ρ τ s i e‖ ≤ (4 * max B 0) * (1 + dgI b ε hor d i) := fun s i => by
    rcases i with e | v
    · refine ⟨by simp [w0W], ?_⟩
      have := (ho s (.inl e)).trans (le_max_left B 0)
      show 4 * ∑ e', ‖ρ s (.inl e) e'‖ ≤ (4 * max B 0) * (1 + 0); linarith
    · refine ⟨by unfold w0W; dsimp only; split_ifs <;> simp, ?_⟩
      have n0 : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
      have := (hv s v).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity : (0:ℝ) ≤ 1 + (v.1.deg : ℝ)))
      show 4 * ∑ e', ‖τ s v e'‖ ≤ (4 * max B 0) * (1 + (v.1.deg : ℝ)); linarith
  refine wm_int (κ := κ) k0 ks (C := N * Real.exp (J * H) * W) (by positivity) J0 (fun c => ?_) fun w hw => ?_
  · suffices q : ∀ γ : Fin (c.1+1) → (Sl d → b.Λ), Measurable fun v : Fin c.1 → ℝ => if γ 0 = α ∧ γ (Fin.last c.1) = α then
        wordF (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u c.2 v γ s else 0 by
      have e : (fun v : Fin c.1 → ℝ => WT b ε P hor d J ρ τ u α ⟨c, v⟩ s) = fun v => ∑ γ : Fin (c.1+1) → (Sl d → b.Λ), if γ 0 = α ∧ γ (Fin.last c.1) = α then
        wordF (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u c.2 v γ s else 0 := rfl
      rw [e]; exact Finset.measurable_sum Finset.univ fun γ _ => q γ
    intro γ
    by_cases h : γ 0 = α ∧ γ (Fin.last c.1) = α
    · simp only [if_pos h]
      have m1 : ∀ (j : Fin c.1) (e : E), Measurable fun v : Fin c.1 → ℝ => slW b ε hor d ρ τ (v j) (c.2 j) e := fun j e => by
        have : ∀ i : Itm b ε hor d, Measurable fun s : ℝ => slW b ε hor d ρ τ s i e := fun i => by
          rcases i with a | v; exacts [hom _ e, hvm v e]
        exact (this _).comp (measurable_pi_apply j)
      have m2 := FH.W13.Phys.path_coord' (T := T) (E := E) (d := d) (f := fun (v : Fin c.1 → ℝ) t x => (nuW b d x (γ (cnt v (u t))) : ℂ)) (g := fun v j => slW b ε hor d ρ τ (v j) (c.2 j))
        (fun j => w0W b ε hor d (c.2 j)) (fun t x => cnt_meas (fun k => (nuW b d x (γ k) : ℂ)) (u t)) m1
      have m3 := (Jet.Coord.base (α := Coord T (Pl d) E) (wmat_meas (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) c.2 γ)).mul m2
      refine (congrArg Measurable (funext fun v => ?_)).mp (m3 s)
      have h1 : (Jet.base 1 : Jet (Coord T (Pl d) E)) = 1 := map_one Jet.scalar
      unfold wordF pathJ; beta_reduce; rw [h1, one_mul, mul_comm (FH.C86Z.weight _ _)]
    · simp only [if_neg h]; exact measurable_const
  · have one : ∀ γ : Fin (w.1.1+1) → (Sl d → b.Λ), ‖wordF (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u w.1.2 w.2 γ s‖ ≤
        (Real.exp (J * H) * ∏ j, (Real.exp (J * H) * ∑ p, ∑ q, ‖matW b ε P hor d (w.1.2 j) p q‖)) * ((∏ j, g (w.1.2 j)) * W) := fun γ => by
      unfold wordF; rw [Jet.base_mul, norm_mul]
      refine mul_le_mul (wmat_le J0 hH w.1.2 hw γ) ((Jet.le_mass _ _).trans ((Jet.mass_mul _ _).trans (mul_le_mul ((Jet.mass_prod _ _).trans ?_) ?_ (Jet.mass_nn _) (Finset.prod_nonneg fun j _ => g0 _)))) (norm_nonneg _) (by positivity)
      · exact Finset.prod_le_prod (fun _ _ => Jet.mass_nn _) fun j _ => (event_mass _ (sl (w.2 j) _).1 _).trans (add_le_add_left (sl (w.2 j) _).2 1)
      · refine weight_mass _ fun t x => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]; exact q_le b _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((Real.exp (J * H) * ∏ j, (Real.exp (J * H) * ∑ p, ∑ q, ‖matW b ε P hor d (w.1.2 j) p q‖)) * ((∏ j, g (w.1.2 j)) * W)) fun γ _ => ?_).trans (le_of_eq ?_))
    · split_ifs
      · exact one γ
      · rw [norm_zero]; have := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) => g0 (w.1.2 j); positivity
    · have k1 : ∀ i, κ i = N * (Real.exp (J * H) * ∑ p, ∑ q, ‖matW b ε P hor d i p q‖) * g i := fun i => by
        show _ * ∑ p, ∑ q, _ = _; simp only [← Finset.mul_sum]; ring
      simp only [k1, Finset.prod_mul_distrib (g := fun j => g (w.1.2 j)), Finset.prod_mul_distrib (f := fun _ => N), Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul]
      push_cast; rw [pow_succ]; simp only [N, Fintype.card_fun]; push_cast; ring
theorem term_int {μ B : ℝ} {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} (h : W14.Reduce.Data b ε μ P hor d ρ τ O B) : W16.TermInt b ε P hor d J ρ τ u :=
  term_int' b ε P hor d J ρ τ u h.good h.eps h.four h.ord h.ordm h.vert h.vertm
end FH.W18
#print axioms FH.W18.mat_sum
#print axioms FH.W18.term_int
