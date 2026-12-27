/-
C86Q_Windows. The corrections to W_a, W_z, W_l on the interval (k+s, k+t] at
one history, as real numbers `corr`. Normalization of the window families,
additivity in the interval, agreement of the z channel with `FH.C86.core`,
and the pathwise bound of their total variation from H9 and `Located`.
-/
import FH.C86Q_NeedA
import FH.C86Q_Var

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.C86P.Physical (Earlier Lists)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-! ### sizes of the couplings -/

theorem onLink_nn (i : Link d) (a : Ac d) : 0 ≤ onLink i a := by
  unfold onLink; split
  · split <;> norm_num
  · exact le_rfl
theorem onLink_sum (a : Ac d) : ∑ i, onLink i a ≤ 1 := by
  unfold onLink; split
  · simp
  · simp

theorem move_le (i : Link d) (a : Ac d) : |C86B.move a i| ≤ onLink i a := by
  have h1 : |C86B.move a i| ≤ 1 :=
    (Finset.single_le_sum (f := fun i => |C86B.move a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (C86B.move_mass a)
  revert h1
  unfold C86B.move onLink
  split
  · split_ifs
    · intro h; simpa [*] using h
    · intro _; simp [*]
  · intro _; simp

theorem chO_le (ch : Fin 3) (a : Ac d) (i : Link d) : |chO q ch a i| ≤ 2 * onLink i a := by
  have := onLink_nn i a
  fin_cases ch
  · exact q.u_le a i
  · exact (move_le i a).trans (by linarith)
  · change |onLink i a| ≤ _
    rw [abs_of_nonneg this]; linarith

theorem chO_two (ch : Fin 3) (a : Ac d) (i : Link d) : |chO q ch a i| ≤ 2 := by
  refine (chO_le q ch a i).trans ?_
  have := (Finset.single_le_sum (f := fun i => onLink i a) (fun i _ => onLink_nn i a) (Finset.mem_univ i)).trans (onLink_sum a)
  linarith

theorem chO_sum (ch : Fin 3) (a : Ac d) : ∑ i, |chO q ch a i| ≤ 2 := by
  refine (Finset.sum_le_sum fun i _ => chO_le q ch a i).trans ?_
  rw [← Finset.mul_sum]
  linarith [onLink_sum a]

theorem chW_sum (hD : D.Good) (ch : Fin 3) (v : (Ysy b ε hor d).V) : ∑ i, |chW q h₂ ch v i| ≤ 2 * (1 + (v.1.deg : ℝ)) := by
  have hd : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
  fin_cases ch
  · exact q.w_le v
  · exact (C86F.Physical.flow_mass hD b ε hor h₂ v).trans (by linarith)
  · change ∑ i : Link d, |(0:ℝ)| ≤ _
    simp; positivity

theorem chW_one (hD : D.Good) (ch : Fin 3) (v : (Ysy b ε hor d).V) (i : Link d) :
    |chW q h₂ ch v i| ≤ 2 * (1 + (v.1.deg : ℝ)) :=
  (Finset.single_le_sum (f := fun i => |chW q h₂ ch v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (chW_sum q h₂ hD ch v)

theorem factor_le (b : SBas D) (ε : ℝ) (hor : Bool) (v : (Ysy b ε hor d).V) :
    ‖C86Z.Physical.factor b ε hor d 0 v‖ ≤ 1 := by
  unfold C86Z.Physical.factor; split <;> simp

/-! ### normalization -/

omit [NeZero d] in
/-- disjoint windows cost once -/
theorem once_win (k : ℕ) (n : ℕ) (x : ℕ → ℝ) (hx : ∀ m < n, x m ≤ x (m+1)) (u e : ℝ) (he : 0 ≤ e) :
    ∑ m : Fin n, (if (k:ℝ) + x m < u ∧ u ≤ k + x (m+1) then e else 0) ≤ e := by
  have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (by omega)).trans (hx _ (by omega))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left he ?_
  have : (Finset.univ.filter fun m : Fin n => (k:ℝ) + x m < u ∧ u ≤ k + x (m+1)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · linarith [mono (i+1) j h j.isLt.le]
    · linarith [mono (j+1) i h i.isLt.le]
  exact_mod_cast this

omit [NeZero J] in
theorem probes_of {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h1 : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ 8) (h2 : ∀ a e, Measurable fun s => ρ s a e)
    (h3 : ∀ s v, ∑ e, ‖τ s v e‖ ≤ 8 * (1 + (v.1.deg : ℝ))) (h4 : ∀ v e, Measurable fun s => τ s v e) :
    Interface.Probes b ε hor d J (noRead J) ρ τ 8 :=
  ⟨by norm_num, fun _ _ a _ _ => by simp, fun _ _ _ t => t.elim, h1, h2, h3, h4⟩

theorem win_meas (k : ℕ) (s t a : ℝ) : Measurable fun u : ℝ => (((if (k:ℝ) + s < u ∧ u ≤ k + t then a else 0 : ℝ)) : ℂ) := by
  have h : MeasurableSet {u : ℝ | (k:ℝ) + s < u ∧ u ≤ k + t} := measurableSet_Ioc
  exact Complex.measurable_ofReal.comp (Measurable.ite h measurable_const measurable_const)

omit [NeZero J] in
theorem wins_probes {E : Type} [Fintype E] (F : Wins d E) (k : ℕ) (hp : ∀ e, ‖F.ph e‖ ≤ 1)
    (h1 : ∀ s a, ∑ e, |(win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).o s a| ≤ 8)
    (h3 : ∀ s v, ∑ e, |(win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).w s v| ≤ 8 * (1 + (v.1.deg : ℝ))) :
    Interface.Probes b ε hor d J (noRead J) (F.O q h₂ k) (F.V q h₂ k) 8 := by
  refine probes_of (fun s a => (Finset.sum_le_sum fun e _ => ?_).trans (h1 s a)) (fun a e => ?_)
    (fun s v => (Finset.sum_le_sum fun e _ => ?_).trans (h3 s v)) (fun v e => ?_)
  · rw [Wins.O, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp e)
  · exact measurable_const.mul (win_meas k _ _ _)
  · rw [Wins.V, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (factor_le b ε hor v)).trans (mul_le_of_le_one_left (abs_nonneg _) (hp e))
  · exact measurable_const.mul (measurable_const.mul (win_meas k _ _ _))

theorem abs_ite {p : Prop} [Decidable p] (x : ℝ) : |if p then x else 0| = if p then |x| else 0 := by
  split <;> simp

omit [NeZero J] in
theorem vary_probes (hD : D.Good) (k n : ℕ) (x : ℕ → ℝ) (hx : ∀ m < n, x m ≤ x (m+1)) (i : Link d) :
    Interface.Probes b ε hor d J (noRead J) ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) 8 := by
  refine wins_probes q h₂ _ k (fun e => by simp [Wins.vary]) (fun s a => ?_) (fun s v => ?_)
  · simp only [win, Wins.vary, abs_ite, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun ch _ => (once_win k n x hx s _ (abs_nonneg _)).trans (chO_two q ch a i)).trans ?_
    norm_num
  · simp only [win, Wins.vary, abs_ite, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun ch _ => (once_win k n x hx s _ (abs_nonneg _)).trans (chW_one q h₂ hD ch v i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
    push_cast; linarith

theorem phase_le (ch : Fin 3) : ‖phase ch‖ ≤ 1 := by unfold phase; split <;> simp

omit [NeZero J] in
theorem part_probes (hD : D.Good) (k n : ℕ) (x : ℕ → ℝ) (hx : ∀ m < n, x m ≤ x (m+1)) (ch : Fin 3) :
    Interface.Probes b ε hor d J (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) 8 := by
  have sw (s : ℝ) (f : Link d → ℝ) : (∑ m : Fin n, ∑ i, if (k:ℝ) + x m < s ∧ s ≤ k + x (m+1) then |f i| else 0) ≤ ∑ i, |f i| := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => once_win k n x hx s _ (abs_nonneg _)
  refine wins_probes q h₂ _ k (fun e => phase_le _) (fun s a => ?_) (fun s v => ?_)
  · simp only [win, Wins.part, abs_ite]
    rw [Fintype.sum_prod_type]
    refine le_trans (sw s fun i => chO q ch a i) ?_
    linarith [chO_sum q ch a]
  · simp only [win, Wins.part, abs_ite]
    rw [Fintype.sum_prod_type]
    have : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
    refine le_trans (sw s fun i => chW q h₂ ch v i) ?_
    linarith [chW_sum q h₂ hD ch v]

/-! ### the corrections on an interval -/

/-- group A of H.13 (modules W13_*, W13L_*)'s `Moments` for all normalized finite families -/
def AllMoments (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 → Interface.Moments b ε P hor d J c R₀ r ρ τ N

/-- the supports which are read on the whole torus -/
def meets (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (X : Finset (pmC d J P hor).Cell) : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop :=
  fun a => ¬ Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) X

theorem on_fibre {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (X : Finset (pmC d J P hor).Cell) (γ : HB d J) (G) :
    (Interface.potN b ε P hor d J c R₀ r ρ τ N).on X γ G =
      fibre (Interface.potN b ε P hor d J c R₀ r ρ τ N) (meets b ε P hor d J c R₀ N X) γ G := by
  unfold PotJ.on fibre PotJ.read meets
  congr 1
  funext a
  by_cases hd : Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) X
  · rw [if_pos hd, if_neg (not_not_intro hd)]
  · rw [if_neg hd, if_pos hd]

variable (P J c R₀ N) in
/-- correction to -iW_a, -iW_z, W_l on (k+s, k+t] at the bond i -/
def corr (k : ℕ) (s t : ℝ) (ch : Fin 3) (i : Link d) (γ : HB d J) : ℝ :=
  resp b ε P hor d J c R₀ N (win q h₂ k s t ch i) (meets b ε P hor d J c R₀ N Finset.univ) γ ∅

theorem wins_carry {E : Type} (F : Wins d E) (k : ℕ) (e : E) :
    Carries (F.O q h₂ k) (F.V q h₂ k) e (F.ph e) (win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

section additive
variable (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
  (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : AllMoments b ε P hor d J c R₀ N)

omit [NeZero J] in
theorem rel_probes {E : Type} [Fintype E] (s : Slope b ε hor d) (Y : E → Slope b ε hor d) (hE : Fintype.card E ≤ 2)
    (hs : (∀ u a, |s.o u a| ≤ 2) ∧ ∀ u v, |s.w u v| ≤ 2 * (1 + (v.1.deg : ℝ)))
    (hY : ∀ e, (∀ u a, |(Y e).o u a| ≤ 2) ∧ ∀ u v, |(Y e).w u v| ≤ 2 * (1 + (v.1.deg : ℝ)))
    (ms : (∀ a, Measurable fun u => s.o u a) ∧ ∀ v, Measurable fun u => s.w u v)
    (mY : ∀ e, (∀ a, Measurable fun u => (Y e).o u a) ∧ ∀ v, Measurable fun u => (Y e).w u v) :
    Interface.Probes b ε hor d J (noRead J) (relO s Y) (relV s Y) 8 := by
  have hc : (Fintype.card E : ℝ) ≤ 2 := by exact_mod_cast hE
  have pn (x : Lab E) : ‖ph x‖ ≤ 1 := by unfold ph; rcases x with ⟨_,_|_⟩ <;> simp
  have mm (x : Lab E) : (∀ a, Measurable fun u => (sl s Y x).o u a) ∧ ∀ v, Measurable fun u => (sl s Y x).w u v := by
    rcases x with ⟨_|_,(_|_)|e⟩ <;> simp only [sl, ends, Slope.zero, Slope.neg, Sum.elim_inl, Sum.elim_inr, if_true, if_false, Bool.false_eq_true]
    all_goals first
      | exact ⟨fun _ => measurable_const, fun _ => measurable_const⟩
      | exact ⟨fun a => (ms.1 a).neg, fun v => (ms.2 v).neg⟩
      | exact ms
      | exact mY e
  have tot (f : Slope b ε hor d → ℝ) (B : ℝ) (hB : 0 ≤ B) (h0 : f Slope.zero = 0) (h1 : f s ≤ B) (h2 : f s.neg ≤ B) (h3 : ∀ e, f (Y e) ≤ B) :
      ∑ x : Lab E, f (sl s Y x) ≤ 4 * B := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [sl, ends, if_true, if_false, Bool.false_eq_true, h0, Finset.sum_const_zero, add_zero, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool]
    have := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h3 e)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith
  refine probes_of (fun u a => ?_) (fun a e => ?_) (fun u v => ?_) (fun v e => ?_)
  · refine (Finset.sum_le_sum fun x _ => ?_).trans ((tot (fun s => |s.o u a|) 2 (by norm_num) (by simp [Slope.zero])
      (hs.1 u a) (by simpa [Slope.neg] using hs.1 u a) fun e => (hY e).1 u a).trans (by norm_num))
    rw [relO, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (pn x)
  · exact measurable_const.mul (Complex.measurable_ofReal.comp ((mm e).1 a))
  · have hd : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((tot (fun s => |s.w u v|) (2 * (1 + (v.1.deg:ℝ))) (by positivity) (by simp [Slope.zero])
      (hs.2 u v) (by simpa [Slope.neg] using hs.2 u v) fun e => (hY e).2 u v).trans (by linarith))
    rw [relV, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (factor_le b ε hor v)).trans (mul_le_of_le_one_left (abs_nonneg _) (pn x))
  · exact measurable_const.mul (measurable_const.mul (Complex.measurable_ofReal.comp ((mm e).2 v)))

theorem win_le (hD : D.Good) (k : ℕ) (s t : ℝ) (ch : Fin 3) (i : Link d) :
    (∀ u a, |(win q h₂ k s t ch i).o u a| ≤ 2) ∧ ∀ u v, |(win q h₂ k s t ch i).w u v| ≤ 2 * (1 + (v.1.deg : ℝ)) := by
  refine ⟨fun u a => ?_, fun u v => ?_⟩
  · simp only [win, abs_ite]; split
    · exact chO_two q ch a i
    · norm_num
  · simp only [win, abs_ite]; split
    · exact chW_one q h₂ hD ch v i
    · positivity

theorem win_mm (k : ℕ) (s t : ℝ) (ch : Fin 3) (i : Link d) :
    (∀ a, Measurable fun u => (win q h₂ k s t ch i).o u a) ∧ ∀ v, Measurable fun u => (win q h₂ k s t ch i).w u v := by
  have h : MeasurableSet {u : ℝ | (k:ℝ) + s < u ∧ u ≤ k + t} := measurableSet_Ioc
  exact ⟨fun a => Measurable.ite h measurable_const measurable_const, fun v => Measurable.ite h measurable_const measurable_const⟩

theorem win_split (k : ℕ) {s m t : ℝ} (h1 : s ≤ m) (h2 : m ≤ t) (ch : Fin 3) (i : Link d) :
    Splits (win q h₂ k s t ch i) (fun x : Bool => if x then win q h₂ k m t ch i else win q h₂ k s m ch i) := by
  have key (u y : ℝ) : (if (k:ℝ) + s < u ∧ u ≤ k + t then y else 0) =
      (if (k:ℝ) + m < u ∧ u ≤ k + t then y else 0) + if (k:ℝ) + s < u ∧ u ≤ k + m then y else 0 := by
    by_cases a1 : (k:ℝ) + s < u <;> by_cases a2 : u ≤ k + t <;> by_cases a3 : (k:ℝ) + m < u
    all_goals (try have a4 := not_lt.mp a3)
    all_goals (try have a5 := not_le.mpr a3)
    all_goals simp [*]
    all_goals (exfalso; first | (have := not_lt.mp a1; linarith) | (have := not_le.mp a2; linarith))
  exact ⟨fun u a => by simpa [win] using key u _, fun u v => by simpa [win] using key u _⟩

include hr hl hm

theorem real_corr (hD : D.Good) (k : ℕ) (s t : ℝ) (ch : Fin 3) (i : Link d) (γ : HB d J) :
    (raw b ε P hor d J c R₀ N (win q h₂ k s t ch i) (meets b ε P hor d J c R₀ N Finset.univ) γ ∅).1 () 0 =
      corr P J c R₀ N q h₂ k s t ch i γ :=
  raw_eq hD hr hl (hm _ _ _ (rel_probes _ _ (by simp) (win_le q h₂ hD ..) (fun _ => win_le q h₂ hD ..) (win_mm q h₂ ..) (fun _ => win_mm q h₂ ..))) _ _ _

theorem corr_add (hD : D.Good) (k : ℕ) {s m t : ℝ} (h1 : s ≤ m) (h2 : m ≤ t) (ch : Fin 3) (i : Link d) (γ : HB d J) :
    corr P J c R₀ N q h₂ k s t ch i γ = corr P J c R₀ N q h₂ k s m ch i γ + corr P J c R₀ N q h₂ k m t ch i γ := by
  have hb (x : Bool) := (show ((∀ u a, |((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).o u a| ≤ 2) ∧
      ∀ u v, |((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).w u v| ≤ 2 * (1 + (v.1.deg : ℝ))) from by
    cases x
    · exact win_le q h₂ hD k s m ch i
    · exact win_le q h₂ hD k m t ch i)
  have hb' (x : Bool) : (∀ a, Measurable fun u => ((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).o u a) ∧
      ∀ v, Measurable fun u => ((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).w u v := by
    cases x
    · exact win_mm q h₂ k s m ch i
    · exact win_mm q h₂ k m t ch i
  have := resp_sum hD (win_split q h₂ k h1 h2 ch i) hr hl
    (hm _ _ _ (rel_probes _ _ (by simp) (win_le q h₂ hD ..) hb (win_mm q h₂ ..) hb'))
    (hm _ _ _ (rel_probes _ _ (by simp) (win_le q h₂ hD ..) (fun _ => win_le q h₂ hD ..) (win_mm q h₂ ..) (fun _ => win_mm q h₂ ..)))
    (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
  unfold corr
  rw [this, Fintype.sum_bool, add_comm]
  rfl
end additive

/-- the z channel is the correction in `FH.C86.core` -/
theorem corr_z (hD : D.Good) {k : ℕ} (hk : k < J) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e : Link d) (γ : HB d J) :
    (C86P.Physical.part b ε P hor d J c.κ c R₀ N h₂ k (meets b ε P hor d J c R₀ N Finset.univ) γ ∅).2 e t =
      corr P J c R₀ N q h₂ k 0 t 1 e γ := by
  have a := C86.read_current (T := Unit) (E := Empty) (P := P) (c := c) (R₀ := R₀) (N := N) 0 k hk (fun _ => t) (fun _ => ⟨h0,h1⟩)
    (C86.noOrd d) (C86.noVer b ε hor d) h₂ hD (meets b ε P hor d J c R₀ N Finset.univ) γ ∅ () e
  have l := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (C86F.Physical.times k hk (fun _ : Unit => t) (fun _ => ⟨h0,h1⟩)) hD 0
    (ρ := C86F.Physical.ordSlope k (fun _ : Unit => t) (C86.noOrd d))
    (τ := C86F.Physical.verSlope b ε hor h₂ k (fun _ : Unit => t) (C86.noVer b ε hor d)) (e' := .inl ((),e))
    (s := win q h₂ k 0 t 1 e)
    ⟨fun u a => by simp [C86F.Physical.ordSlope, C86F.Physical.window, win, chO],
      fun u v => by simp [C86F.Physical.verSlope, C86F.Physical.window, win, chW]⟩
    (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (a.symm.trans l))

/-! ### H.9 -/

/-- group A of H.13 (modules W13_*, W13L_*)'s H9 for the three channels on one bond and the consecutive
windows of any partition of an interval of length ≤ 1/2, S = everything. -/
def H9w (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (Cs δ₀ : ℝ) : Prop :=
  ∀ k < J, ∀ (i : Link d) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 → t - s ≤ 1/2 → ∀ (n : ℕ) (x : ℕ → ℝ), x 0 = s → x n = t →
    (∀ m < n, x m ≤ x (m+1)) →
    Interface.H9 b ε P hor d J c R₀ (noRead J) ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N Cs δ₀ (t-s) Finset.univ

/-- a leg on the torus is a leg at the cell of the probe -/
theorem leg_cell (hloc : Located b ε hor d q h₂ P J c R₀ N) {E : Type} [Fintype E] (F : Wins d E) (k : Fin J) (e : E)
    (h0 : 0 ≤ F.lo e) (h1 : F.hi e ≤ 1) (γ : HB d J) (G) (u) (hu : ∃ j, u j = some (.inr e)) :
    ((Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).on Finset.univ γ G) u =
      ((Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).on {cel (F.li e) k} γ G) u := by
  unfold PotJ.on PotJ.read sumJ
  refine tsum_congr fun a => ?_
  by_cases hz : cel (F.li e) k ∈ (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a
  · beta_reduce
    rw [if_neg (Finset.not_disjoint_iff.mpr ⟨_,hz,Finset.mem_univ _⟩),
      if_neg (Finset.not_disjoint_iff.mpr ⟨_,hz,Finset.mem_singleton_self _⟩)]
  · have h := hloc F k e h0 h1 a hz γ G u hu
    beta_reduce
    split_ifs <;> first | rfl | exact h | exact h.symm

theorem short (hD : D.Good) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
    (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : AllMoments b ε P hor d J c R₀ N)
    (hloc : Located b ε hor d q h₂ P J c R₀ N) {Cs δ₀ : ℝ} (h9 : H9w b ε P hor d J c R₀ N q h₂ Cs δ₀)
    {k : ℕ} (hk : k < J) (i : Link d) (γ : HB d J) :
    Short (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) (HR.varpi Cs (1/2) c.ν δ₀ R₀) := by
  intro s t hs hst ht hh n x x0 xn hx
  have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (by omega)).trans (hx _ (by omega))
  have lo : ∀ m ≤ n, 0 ≤ x m := fun m hm => hs.trans (x0 ▸ mono 0 m (by omega) hm)
  have up : ∀ m ≤ n, x m ≤ 1 := fun m hm => (mono m n hm le_rfl).trans (xn ▸ ht)
  refine le_trans (le_of_eq ?_) ((?_ : ∑ e : Fin n × Fin 3, ‖(((Interface.potN b ε P hor d J c R₀ (noRead J)
    ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N).on {cel i ⟨k,hk⟩} γ ∅) (one e))‖ ≤ _).trans
      (h9 k hk i s t hs hst ht hh n x x0 xn hx γ ∅ (cel i ⟨k,hk⟩)))
  · rw [← Fin.sum_univ_eq_sum_range (fun m => gap (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) (x m) (x (m+1))), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ch _ => ?_
    have e1 := leg_cell q h₂ hloc (Wins.vary n x i) ⟨k,hk⟩ (m,ch) (lo m m.isLt.le) (up (m+1) m.isLt) γ ∅ (one (m,ch)) ⟨0, by simp [one]⟩
    have e2 := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (wins_carry q h₂ (Wins.vary n x i) k (m,ch))
      (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
    rw [← on_fibre] at e2
    have e3 := e1.symm.trans e2
    rw [show ‖(((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N).on
      {cel i ⟨k,hk⟩} γ ∅) (one (m,ch)))‖ = _ from congrArg norm e3, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    change |corr P J c R₀ N q h₂ k 0 (x (m+1)) ch i γ - corr P J c R₀ N q h₂ k 0 (x m) ch i γ| = |corr P J c R₀ N q h₂ k (x m) (x (m+1)) ch i γ|
    rw [corr_add q h₂ hr hl hm hD k (lo m m.isLt.le) (hx m m.isLt), add_sub_cancel_left]
  · unfold Interface.oneEvent
    exact Finset.single_le_sum (f := fun s : Fin 4 => ∑ e : Fin n × Fin 3, ‖((Interface.potN b ε P hor d J c R₀ (noRead J)
      ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N).on {cel i ⟨k,hk⟩} γ ∅) (Function.update Slot.vacant s (some (.inr e)))‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ 0)

#print axioms real_corr
#print axioms corr_add
#print axioms corr_z
#print axioms short
end FH.C86Q
