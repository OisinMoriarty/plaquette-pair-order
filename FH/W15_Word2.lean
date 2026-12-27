/-
FH.W15_Word2. **`psi_word`: the ordered trace with probe strengths `|y| < 1` is the word expansion about the diagonal evolution**, slopes only
measurable in time. No axioms, no `sorry`.
-/
import FH.W15_Word
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.W16
open FH.AR (Simp simp_meas)
noncomputable section
namespace FH.W15
open Classical FH.V84T FH.V84Z FH.C FH.C86Z FH.W13 FH.W14
variable {n : Type} [Fintype n] [DecidableEq n] {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {ι : Type} [Countable ι]
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] FH.AR.nrg FH.AR.nal FH.AR.nalR FH.AR.cpl
variable {Z : Src n T X E} {x : Fin 4 → Coord T X E} {a : n → ℝ} {M : ι → Matrix n n ℂ} {w0 : ι → ℂ} {c : ℝ → ι → E → ℂ} {N : X → n → ℝ} {C : ι → ℝ}

variable (Z x M w0 c) in
def Hw (y : Fld) (r : ℝ) (l : ι) : Matrix n n ℂ := cut Z.β (fun r => ev x w0 c y r l) r • M l
variable (Z x N) in
def gs (y : Fld) (i : Fin 4) (κ : n) : ℂ := 1 + y i * nb x N i κ

theorem WD.C0 (h : WD Z a M w0 c N C) (l) : 0 ≤ C l := (norm_nonneg _).trans (h.wb l)
theorem eo_le (h : WD Z a M w0 c N C) (r l) (k : Coord T X E) : ‖eventOnly (T := T) (X := X) (c r l) k‖ ≤ C l := by
  rcases k with b | e
  · simpa [eventOnly] using h.C0 l
  · exact h.cb r l e
theorem ev_le (h : WD Z a M w0 c N C) {y : Fld} (hy : y ∈ Bl 1) (r l) : ‖ev x w0 c y r l‖ ≤ 5 * C l := by
  unfold ev
  refine (norm_add_le _ _).trans ?_
  have : ‖∑ k, y k * eventOnly (T := T) (X := X) (c r l) (x k)‖ ≤ ∑ k : Fin 4, C l := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (y_le hy k)).trans (eo_le h r l _))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have := h.wb l
  push_cast at *; linarith
theorem ev_meas (h : WD Z a M w0 c N C) (y : Fld) (l) : Measurable fun r => ev x w0 c y r l := by
  unfold ev
  refine measurable_const.add (Finset.measurable_sum _ fun k _ => Measurable.const_mul ?_ _)
  rcases x k with b | e
  · exact measurable_const
  · exact h.cm l e
theorem nm_nn (A : Matrix n n ℂ) : 0 ≤ nm A := by unfold nm; positivity
theorem WD.sn (h : WD Z a M w0 c N C) : Summable fun l => 5 * C l * nm (M l) := by
  have : (fun l => 5 * C l * nm (M l)) = fun l => ∑ i, ∑ j, 5 * ((C l * ‖M l i j‖) * ‖(Matrix.single i j (1:ℂ) : Matrix n n ℂ)‖) := by
    funext l; unfold nm; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact summable_sum fun i _ => summable_sum fun j _ => ((h.sm i j).mul_right _).mul_left _

theorem Hw_gl (h : WD Z a M w0 c N C) {y : Fld} (hy : y ∈ Bl 1) {K : ℝ → ℝ → Matrix n n ℂ} {d : ℝ} (hK : BG K d) : Gl K (Hw Z x M w0 c y) d fun l => 5 * C l * nm (M l) := by
  refine ⟨hK.m, hK.b, fun l => ?_, fun l r => ?_, h.sn⟩
  · exact (Measurable.ite (cut_set _) (ev_meas h y l) measurable_const).stronglyMeasurable.smul_const _
  · unfold Hw
    refine (norm_smul_le _ _).trans (mul_le_mul ?_ (le_nm _) (norm_nonneg _) (by have := h.C0 l; positivity))
    unfold cut; split_ifs
    · exact ev_le h hy r l
    · rw [norm_zero]; have := h.C0 l; positivity

/-- the constant part of the slope -/
def Bc (Z : Src n T X E) (a : n → ℝ) : Matrix n n ℂ := -Z.Y + diagonal fun κ => (a κ : ℂ)

theorem tot_eq (h : WD Z a M w0 c N C) {y : Fld} (hy : y ∈ Bl 1) {r : ℝ} (r0 : 0 < r) :
    tot (Hw Z x M w0 c y) r = off Z.β (Bc Z a) r + tot (Hs Z x y) r := by
  have e1 : tot (Hs Z x y) r = Hs Z x y r () := by unfold tot; exact tsum_eq_single () fun b h => absurd (Subsingleton.elim b _) h
  rw [e1]
  unfold Hs off tot Hw
  by_cases hr : r ≤ Z.β
  · simp only [cut_in (show 0 < r ∧ r ≤ Z.β from ⟨r0, hr⟩), if_pos hr]
    have s1 : Summable fun l => ev x w0 c y r l • M l := Summable.of_norm_bounded h.sn fun l =>
      (norm_smul_le _ _).trans (mul_le_mul (ev_le h hy r l) (le_nm _) (norm_nonneg _) (by have := h.C0 l; positivity))
    ext i j
    have h1 := s1.hasSum.mapL (FH.AR.ent i j)
    refine h1.unique ?_
    have ob : ∀ k, HasSum (fun l => eventOnly (T := T) (X := X) (c r l) (x k) * M l i j) (Ob Z x k r i j) := fun k => by
      unfold Ob
      rcases x k with b | e
      · simpa [eventOnly] using hasSum_zero
      · exact h.om r e i j
    have h2 := (h.ym i j).add (hasSum_sum fun k (_ : k ∈ Finset.univ) => (ob k).mul_left (y k))
    show HasSum _ ((Bc Z a) i j + Ps Z x y r i j)
    have e2 : Ps Z x y r i j = ∑ k, y k * Ob Z x k r i j := by
      unfold Ps; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]
    rw [e2]
    refine h2.congr_fun fun l => ?_
    show (ev x w0 c y r l • M l) i j = _
    rw [Matrix.smul_apply, smul_eq_mul, ev, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · have k : ¬ (0 < r ∧ r ≤ Z.β) := fun h => hr h.2
    simp [cut_out k, if_neg hr]

theorem Bs_diag (h : WD Z a M w0 c N C) (y : Fld) : Bs Z x y = fun i => diagonal (gs x N y i) := by
  funext i
  unfold Bs Bb gs nb
  rcases x i with ⟨t,b⟩ | e
  · dsimp only
    rw [h.dn b, ← diagonal_one, ← diagonal_smul, diagonal_add]; rfl
  · dsimp only
    rw [smul_zero, add_zero, ← diagonal_one]; congr 1; funext κ; simp

/-- **the solution about `e^{-βY}` is the solution about the diagonal evolution** -/
theorem dy_same (h : WD Z a M w0 c N C) (hZ : Z.Ok) {y : Fld} (hy : y ∈ Bl 1) : ∃ d q p, Gl (insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x)) (Hw Z x M w0 c y) d (fun l => 5 * C l * nm (M l)) ∧
    Gl (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) q (fun _ => p) ∧
    dy (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) (Z.β+1) = dy (insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x)) (Hw Z x M w0 c y) (Z.β+1) := by
  have b0 := hZ.pos.le
  have T0 : 0 ≤ Z.β + 1 := by linarith
  have bV : ∃ c, BG (V0 Z.β Z.Y) c := by rw [V0_U hZ.herm]; exact U_BG _ b0
  have bD : ∃ c, BG (D0 Z.β a) c := by rw [D0_U]; exact U_BG _ b0
  have oB : StronglyMeasurable (off Z.β (Bc Z a)) := StronglyMeasurable.ite measurableSet_Iic stronglyMeasurable_const stronglyMeasurable_const
  have oBb : ∀ s, ‖off Z.β (Bc Z a) s‖ ≤ ‖Bc Z a‖ := fun s => by unfold off; split_ifs; exacts [le_rfl, by rw [norm_zero]; exact norm_nonneg _]
  have ke := base_eq (Y := Z.Y) (B := Bc Z a) (a := a) hZ.herm (by unfold Bc; abel) b0 (Z.β+1)
  obtain ⟨⟨d, hD⟩, ⟨q, hV⟩, ke⟩ := insW_eq bD bV oB oBb ke 4 (Bs Z x y) (bt Z x)
  obtain ⟨p, p0, Pm, Pb⟩ := Hs_gl (x := x) hZ y
  have gs : Gl (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) q fun _ => p := ⟨hV.m, hV.b, fun _ => Pm, fun _ => Pb, summable_of_finite_support (Set.toFinite _)⟩
  have gw := Hw_gl (x := x) h hy hD
  refine ⟨d, q, p, gw, gs, ?_⟩
  have M1 := gs.M0
  have M2 := gw.M0
  have F1 := gs.y_BM (Z.β+1)
  have F2 := gw.y_BM (Z.β+1)
  have f1 : 0 ≤ yb q (∑' _ : Unit, p) (Z.β+1) := (norm_nonneg _).trans (F1.b 0 le_rfl T0)
  have P1 : BM (Z.β+1) (tot (Hs Z x y)) (∑' _ : Unit, p) := ⟨gs.tm, fun s _ _ => gs.tb s⟩
  have P2 : BM (Z.β+1) (tot (Hw Z x M w0 c y)) (∑' l, 5 * C l * nm (M l)) := ⟨gw.tm, fun s _ _ => gw.tb s⟩
  have r1 := resolvent T0 (hD.bk _) (hV.bk _) (B := off Z.β (Bc Z a)) (β := ‖Bc Z a‖) ⟨oB, fun s _ _ => oBb s⟩ P1 F1 hD.c0 hV.c0 (norm_nonneg _) M1 f1 ke fun t h0 _ => dy_eq gs h0
  refine vo_uniq (hD.bk (Z.β+1)) P2 F1 F2 hD.c0 M2 (fun t h0 h3 => ?_) (fun t h0 _ => dy_eq gw h0) (Z.β+1) T0 le_rfl
  rw [r1 t h0 h3]
  congr 1
  unfold vo
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  show _ * (off Z.β (Bc Z a) s + tot (Hs Z x y) s) * _ = _
  rw [← tot_eq (x := x) h hy hs.1]

theorem tr_ck (h : WD Z a M w0 c N C) (hZ : Z.Ok) (y : Fld) {m : ℕ} (l : Fin m → ι) {u : Fin m → ℝ} (hu : u ∈ Simp m Z.β) :
    trC (ck (insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x)) (Hw Z x M w0 c y) m l u (Z.β+1)) = Phi Z x a M w0 c N y l u := by
  have b0 := hZ.pos.le
  let δ : ℝ → ℝ → n → ℂ := fun t s κ => Complex.exp (-(((cl Z.β t - cl Z.β s) * a κ : ℝ) : ℂ)) * ∏ i, if s ≤ bt Z x i ∧ bt Z x i < t then gs x N y i κ else 1
  have hK : ∀ t s, s ≤ t → insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x) t s = diagonal (δ t s) := fun t s hst => by
    rw [Bs_diag h y]; exact D_ins Z.β a 4 (gs x N y) (bt Z x) t s hst
  have cp : ∀ α, ck (insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x)) (Hw Z x M w0 c y) m l u (Z.β+1) α α = _ := fun α => ck_path δ (fun r l => cut Z.β (fun r => ev x w0 c y r l) r) M _ m l u (Z.β+1) hu.2 (fun j => (hu.1 j).1.le) (fun j => (hu.1 j).2.le.trans (by linarith)) (by linarith) hK α α
  rw [trC_apply, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun α _ => cp α, Finset.sum_comm]
  unfold Phi
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hc : γ 0 = γ (Fin.last m)
  · rw [Finset.sum_eq_single (γ 0) (fun α _ h => if_neg fun h' => h h'.1.symm) (by simp), if_pos ⟨rfl, hc.symm⟩, if_pos hc]
    have s1 := samp_prod hu.2 (t := Z.β+1) (bt Z x) (fun i => ⟨(bt_mem (x := x) hZ i).1, by linarith [(bt_mem (x := x) hZ i).2]⟩) (gs x N y) γ
    have tl : ∀ j, cl Z.β (tL u j) = tL u j := fun j => by
      unfold tL; split_ifs with hj
      · exact cl_id (hu.1 _).1.le (hu.1 _).2.le
      · exact cl_id le_rfl b0
    have tr : ∀ j, cl Z.β (FH.W16.tR (Z.β+1) u j) = FH.W16.tR Z.β u j := fun j => by
      unfold FH.W16.tR; split_ifs with hj
      · exact cl_id (hu.1 _).1.le (hu.1 _).2.le
      · unfold cl; rw [min_eq_right (by linarith), max_eq_right b0]
    have c1 : ∀ j, cut Z.β (fun r => ev x w0 c y r (l j)) (u j) = ev x w0 c y (u j) (l j) := fun j => cut_in ⟨(hu.1 j).1, (hu.1 j).2.le⟩
    simp only [δ, c1]
    rw [Finset.prod_mul_distrib, s1, Finset.prod_mul_distrib, wmat, ← Complex.exp_sum]
    simp only [tl, tr, gs]
    push_cast
    rw [Finset.sum_neg_distrib]
    ring
  · rw [if_neg hc]
    exact Finset.sum_eq_zero fun α _ => if_neg fun h' => hc (h'.1.trans h'.2.symm)

/-- **(A2), function form** -/
theorem psi_word (h : WD Z a M w0 c N C) (hZ : Z.Ok) {y : Fld} (hy : y ∈ Bl 1) :
    psi Z x y = ∑' m : ℕ, ∑' l : Fin m → ι, ∫ u in Simp m Z.β, Phi Z x a M w0 c N y l u := by
  obtain ⟨d, q, p, gw, gs, e⟩ := dy_same (x := x) h hZ hy
  have b0 := hZ.pos.le
  unfold psi
  rw [show (fun m => term Z x m y) = _ from funext fun m => term_dn hZ y gs m]
  have h1 := ((gs.ns (Z.β+1)).of_norm.hasSum.mapL trC).tsum_eq
  have h2 := ((gw.ns (Z.β+1)).of_norm.hasSum.mapL trC).tsum_eq
  have e' : ∑' m, dn (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) m (Z.β+1) = ∑' m, dn (insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x)) (Hw Z x M w0 c y) m (Z.β+1) := e
  rw [h1, e', ← h2]
  refine tsum_congr fun m => ?_
  refine (((gw.ds m (Z.β+1)).of_norm.hasSum.mapL trC).tsum_eq).symm.trans ?_
  refine tsum_congr fun l => ?_
  rw [dk_simp gw m l (by linarith), ← trC.integral_comp_comm (ck_int gw m l _ _),
    simp_off (β := Z.β) (by linarith) fun u hu => by
      rw [ck_off (K := insW (D0 Z.β a) 4 (Bs Z x y) (bt Z x)) (H := Hw Z x M w0 c y) (β := Z.β) (fun r i h => by unfold Hw; rw [cut_out fun h' => absurd h'.2 (not_le.2 h), zero_smul]) m l u _ hu, map_zero]]
  exact setIntegral_congr_fun (simp_meas _ _) fun u hu => tr_ck h hZ y l hu

theorem Phi_meas (h : WD Z a M w0 c N C) (hZ : Z.Ok) {y : Fld} (hy : y ∈ Bl 1) {m : ℕ} (l : Fin m → ι) :
    AEStronglyMeasurable (fun u => Phi Z x a M w0 c N y l u) ((volume : Measure (Fin m → ℝ)).restrict (Simp m Z.β)) := by
  obtain ⟨d, q, p, gw, gs, e⟩ := dy_same (x := x) h hZ hy
  refine ((trC.integrable_comp (ck_int gw m l Z.β (Z.β+1))).aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem (simp_meas _ _)] with u hu
  exact tr_ck h hZ y l hu
#print axioms psi_word
#print axioms Phi_meas
end FH.W15
