/-
FH.K_D15: **Lemma D.15 is proved as encoded** (`FH.D_15 ρ`, every `ρ > 0`), so the field `d15` of `Asm14R` can go. Proof: K_DA (weak curl), K_DB (laminate without cutoff), K_DC (cubes), K_DD (induction), K_DE (base field).
No axioms, no `sorry`.
-/
import FH.K_DE
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.K
open FH

def q0 : Cu := (0, 0, 0, 0)
theorem ix_q0 (i : Fin 3) : ix q0 i = 0 := by fin_cases i <;> rfl
theorem mem_q0 {x : V3_D} : x ∈ dyCube q0 ↔ ∀ i, 0 ≤ x i ∧ x i < 1 := by rw [mem_dy]; simp only [ix_q0]; simp [q0]
theorem vd_q0 : vd q0 := fun i => by rw [ix_q0]; simp [q0]
theorem cube_ae : (dyCube q0 : Set V3_D) =ᵐ[volume] cube := by
  have e : (dyCube q0 : Set V3_D) = Set.univ.pi fun _ => Set.Ico 0 1 := by ext x; rw [mem_q0]; simp [Set.mem_pi]
  rw [e]
  exact (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin 3 => volume) (f := fun _ => 0) (g := fun _ => 1)).trans (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 3 => volume)).symm
theorem side {S : Set V3_D} (hS : IsPreconnected S) (i k : Fin 3) (h : ∀ x ∈ S, x i ≠ x k) : (∀ x ∈ S, x i < x k) ∨ ∀ x ∈ S, x k < x i := by
  by_contra hn
  push_neg at hn
  obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hn
  have c : Continuous fun x : V3_D => x i - x k := (continuous_apply i).sub (continuous_apply k)
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hb ha c.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  exact h z hz (by have : z i - z k = 0 := e; linarith)
theorem sqrt_le {v : V3_D} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |v i| ≤ B) : Real.sqrt (V3_D.sq v) ≤ 3 * B := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  unfold V3_D.sq; rw [Fin.sum_univ_three]
  have t : ∀ i, v i ^ 2 ≤ B ^ 2 := fun i => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
  nlinarith [t 0, t 1, t 2, sq_nonneg B]
theorem le_sqrt (v : V3_D) (i : Fin 3) : |v i| ≤ Real.sqrt (V3_D.sq v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
theorem U0_bd {a : Fin 3 → ℝ} {c1 c2 g : ℝ} (ha : ∀ i, |a i| ≤ g) (h1 : |c1| ≤ 2 * g) (h2 : |c2| ≤ 2 * g) (x : V3_D) (i : Fin 3) : |U0 a c1 c2 x i| ≤ 5 * g := by
  have g0 : 0 ≤ g := (abs_nonneg _).trans (ha 0)
  have t : ∀ (p : Prop) [Decidable p] (c : ℝ), |c| ≤ 2 * g → |if p then c else 0| ≤ 2 * g := fun p _ c hc => by split_ifs; exacts [hc, by simpa using g0]
  have b0 := abs_le.1 (ha 0); have b1 := abs_le.1 (ha 1); have b2 := abs_le.1 (ha 2)
  have k1 := abs_le.1 (t (x 0 < x 1) c1 h1); have k2 := abs_le.1 (t (x 1 < x 0) c1 h1)
  have k3 := abs_le.1 (t (x 1 < x 2) c2 h2); have k4 := abs_le.1 (t (x 2 < x 1) c2 h2)
  unfold U0
  refine abs_le.2 ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> constructor <;> linarith

theorem sumF (h : Face → ℝ) : ∑ F, h F = h .x1lo + h .x1hi + h .x2lo + h .x2hi + h .tlo + h .thi := by
  have : (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} := by ext F; cases F <;> simp
  rw [this]
  repeat rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_singleton]; ring

/-- **Lemma D.15** -/
theorem d15 {ρ : ℝ} (hρ : 0 < ρ) : D_15 ρ := by
  classical
  refine ⟨9, 72, fun gbar Hv g0 hHv η hη => ?_⟩
  obtain ⟨J0, -, c0⟩ := ev_lt hρ 72 (show 0 < η / 3 by linarith) 0
  have p8 : (0 : ℝ) < 8 ^ J0 := by positivity
  set ε' := η / 3 / 8 ^ J0 with hε'
  have e0 : 0 < ε' := by positivity
  obtain ⟨J3, hJ3, IH⟩ := lam hρ 3 J0 ε' e0
  refine ⟨J3, ((Finset.range (J3 + 1)).biUnion lev).card, fun n w hw g hg hs M hM => ?_⟩
  set W := Set.range w with hWd
  have Hv0 : 0 < Hv := by linarith
  have M0 : 0 ≤ M := by
    have : (0 : V3_D) ∈ convexHull ℝ W := hw (by simp [V3_D.sq]; positivity)
    obtain ⟨v, k, rfl⟩ := convexHull_nonempty_iff.1 ⟨_, this⟩
    exact (Real.sqrt_nonneg _).trans (hM k)
  have hWM : ∀ v ∈ W, ∀ i, |v i| ≤ M := by rintro _ ⟨k, rfl⟩ i; exact (le_sqrt _ i).trans (hM k)
  -- the base field
  let a : Fin 3 → ℝ := ![g .x1hi, g .x2hi, g .thi]
  set c1 : ℝ := -(g .x1lo + g .x1hi) with hc1
  set c2 : ℝ := g .tlo + g .thi with hc2
  have ha : ∀ i, |a i| ≤ gbar := fun i => by fin_cases i <;> exact hg _
  have two : ∀ F G, |g F + g G| ≤ 2 * gbar := fun F G => (abs_add_le _ _).trans (by linarith [hg F, hg G])
  have b1 : |c1| ≤ 2 * gbar := by rw [hc1, abs_neg]; exact two _ _
  have b2 : |c2| ≤ 2 * gbar := two _ _
  set u := U0 a c1 c2 with hu
  have ub := U0_bd ha b1 b2
  -- exceptional cubes of level `J0`
  let νa : V3_D := ![1, -1, 0]
  let νb : V3_D := ![0, 1, -1]
  have da : ∀ x, dot3_D νa x = x 0 - x 1 := fun x => by simp [dot3_D, νa, Fin.sum_univ_three]; ring
  have db : ∀ x, dot3_D νb x = x 1 - x 2 := fun x => by simp [dot3_D, νb, Fin.sum_univ_three]; ring
  set B : Finset Cu := (Finset.univ.biUnion fun i : Fin 3 => mt J0 (E3 i) 0 ∪ mt J0 (E3 i) (1 - (2 ^ J0)⁻¹)) ∪ (mt J0 νa 0 ∪ mt J0 νb 0) with hB
  let f : Cu → ℝ := fun p => (if p ∈ B then cs ρ J0 else 0) + ε'
  have k0 : (0 : ℝ) ≤ 8 * M * ((3 : ℕ) : ℝ) := by positivity
  have S : Sol W (8 * M * (3 : ℕ)) ρ J3 q0 u (∑ p ∈ desc q0 J0, f p) := by
    refine Sol.split k0 vd_q0 (Nat.zero_le _) fun p hp => ?_
    obtain ⟨⟨pj, pv⟩, -⟩ := mem_desc.1 hp
    by_cases hpB : p ∈ B
    · refine Sol.exc k0 (by omega) pv ?_
      rw [pj]; simp only [f, if_pos hpB]; linarith
    have eps : ε' ≤ f p := by simp only [f, if_neg hpB, zero_add]; exact le_rfl
    have n1 : ∀ i, p ∉ mt J0 (E3 i) 0 := fun i h => hpB (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ h⟩))
    have n2 : ∀ i, p ∉ mt J0 (E3 i) (1 - (2 ^ J0)⁻¹) := fun i h => hpB (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ h⟩))
    have n3 : p ∉ mt J0 νa 0 := fun h => hpB (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have n4 : p ∉ mt J0 νb 0 := fun h => hpB (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    have pnb : nb p := by
      refine ⟨pv, fun i => ⟨fun h => not_mt ⟨pj, pv⟩ (n1 i) (corner_mem p) ?_, fun h => not_mt ⟨pj, pv⟩ (n2 i) (corner_mem p) ?_⟩⟩
      · rw [dot_E3]; unfold corner; rw [h]; simp
      · rw [dot_E3]; unfold corner
        have := two_pos' J0
        rw [h, pj, Nat.cast_sub Nat.one_le_two_pow]; push_cast; field_simp
    have s1 := side (dy_conn p) 0 1 fun x hx e => not_mt ⟨pj, pv⟩ n3 hx (by rw [da, e, sub_self])
    have s2 := side (dy_conn p) 1 2 fun x hx e => not_mt ⟨pj, pv⟩ n4 hx (by rw [db, e, sub_self])
    have const : ∀ x ∈ dyCube p, u x = u (corner p) := fun x hx => by
      have hc := corner_mem p
      rw [hu]; unfold U0
      rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> simp only [s1 x hx, s1 _ hc, s2 x hx, s2 _ hc, not_lt_of_gt (s1 x hx), not_lt_of_gt (s1 _ hc), not_lt_of_gt (s2 x hx), not_lt_of_gt (s2 _ hc), if_true, if_false]
    have inb : V3_D.sq (u (corner p)) ≤ Hv ^ 2 := by
      unfold V3_D.sq; rw [Fin.sum_univ_three]
      have t : ∀ i, u (corner p) i ^ 2 ≤ (5 * gbar) ^ 2 := fun i => sq_le_sq' (abs_le.1 (ub _ i)).1 (abs_le.1 (ub _ i)).2
      nlinarith [t 0, t 1, t 2, sq_nonneg gbar]
    exact ((IH p pj pnb W M hWM _ (hull_Cm (hw inb))).mono le_rfl le_rfl eps).congr const
  have cost : ∑ p ∈ desc q0 J0, f p < η := by
    have t1 : ∑ p ∈ desc q0 J0, f p ≤ B.card * cs ρ J0 + 8 ^ J0 * ε' := by
      simp only [f]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add (sum_ite_card _ _ (cs_nn _ _)) (mul_le_mul_of_nonneg_right ?_ e0.le)
      exact_mod_cast (Finset.card_le_card fun p hp => mem_lev.2 (mem_desc.1 hp).1).trans (card_lev J0)
    have t2 : (B.card : ℝ) * cs ρ J0 ≤ 72 * rr ρ J0 := by
      have h1 : B.card ≤ (∑ i : Fin 3, ((mt J0 (E3 i) 0).card + (mt J0 (E3 i) (1 - (2 ^ J0)⁻¹)).card)) + ((mt J0 νa 0).card + (mt J0 νb 0).card) :=
        (Finset.card_union_le _ _).trans (add_le_add (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _)) (Finset.card_union_le _ _))
      have la : ∀ i, |νa i| ≤ 1 := fun i => by fin_cases i <;> simp [νa]
      have lb : ∀ i, |νb i| ≤ 1 := fun i => by fin_cases i <;> simp [νb]
      have h2 : B.card ≤ 72 * 4 ^ J0 := by
        have e := fun (i : Fin 3) c => mt_card (E3_le i) ⟨i, by simp [E3]; norm_num⟩ J0 c
        have e1 := mt_card la ⟨0, by simp [νa]; norm_num⟩ J0 0
        have e2 := mt_card lb ⟨1, by simp [νb]; norm_num⟩ J0 0
        refine h1.trans ((add_le_add (Finset.sum_le_sum fun i _ => add_le_add (e i _) (e i _)) (add_le_add e1 e2)).trans ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
      rw [← cs_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (cs_nn _ _)
    have t3 : (8 : ℝ) ^ J0 * ε' = η / 3 := by rw [hε']; field_simp
    linarith
  obtain ⟨V, P, E, h⟩ := S
  have Ub : ∀ x i, |u x i + V x i| ≤ 5 * gbar + 24 * M := fun x i => (abs_add_le _ _).trans (add_le_add (ub x i) ((h.bd x i).trans (le_of_eq (by push_cast; ring))))
  have Us : ∀ x, Real.sqrt (V3_D.sq (u x + V x)) ≤ 72 * (gbar + M) := fun x => (sqrt_le (by positivity) (Ub x)).trans (by linarith)
  have Um : Measurable fun x => u x + V x := (U0_meas a c1 c2).add h.meas
  refine ⟨fun x => u x + V x, ⟨Um, ?_⟩, ?_, Us, P, E, ?_, fun q hq => ?_, fun x hx => ?_, h.disj, fun q hq => ?_, h.cost.trans_lt cost, fun q hq hb => ?_⟩
  · refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.1 (Us x)).2) ?_
    rw [setLIntegral_const]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (measure_mono fun x hx => ?_) (isCompact_Icc (a := (0 : V3_D)) (b := 1)).measure_lt_top)
    exact ⟨fun k => (hx k trivial).1.le, fun k => (hx k trivial).2.le⟩
  · intro φ hφ
    have cφ : ContDiff ℝ 1 φ := hφ.of_le (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
    obtain ⟨i1, w1⟩ := U0_work a c1 c2 cφ
    obtain ⟨i2, w2⟩ := h.wz φ hφ
    have w3 : ∫ x in cube, ∑ i, V x i * fderiv ℝ φ x (E3 i) = 0 := by
      rw [← setIntegral_congr_set cube_ae, setIntegral_eq_integral_of_forall_compl_eq_zero, w2]
      intro x hx; rw [h.supp x hx]; simp
    have e : workOf (fun x => u x + V x) φ = ∑ F, g F * Fc φ (axis F).1 (axis F).2 := by
      unfold workOf
      have : (fun x => ∑ i, (u x + V x) i * fderiv ℝ φ x (Pi.single i 1)) = fun x => (∑ i, u x i * fderiv ℝ φ x (E3 i)) + ∑ i, V x i * fderiv ℝ φ x (E3 i) := by
        funext x; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
      rw [this, integral_add i1 i2.integrableOn, w1, w3]
      have hs' : g .x1lo + g .x1hi + g .x2lo + g .x2hi + g .tlo + g .thi = 0 := by rw [← hs, sumF]
      have r : ∑ F, g F * Fc φ (axis F).1 (axis F).2 = g .x1lo * Fc φ 0 0 + g .x1hi * Fc φ 0 1 + g .x2lo * Fc φ 1 0 + g .x2hi * Fc φ 1 1 + g .tlo * Fc φ 2 0 + g .thi * Fc φ 2 1 := sumF _
      rw [r, Fin.sum_univ_three]
      show g .x1hi * _ + g .x2hi * _ + g .thi * _ - _ + _ + _ + 0 = _
      rw [hc1, hc2]
      linear_combination -(Fc φ 1 0) * hs'
    rw [e]
    exact tendsto_const_nhds.congr fun j => (pairJ_const g hφ.continuous j).symm
  · rw [← Finset.card_union_of_disjoint h.disj]
    refine Finset.card_le_card fun p hp => Finset.mem_biUnion.2 ⟨p.1, Finset.mem_range.2 (Nat.lt_succ_of_le (h.sub p hp).1), mem_lev.2 ⟨rfl, (h.sub p hp).2.1⟩⟩
  · have := h.sub q hq; exact ⟨this.1, this.2.1 0, this.2.1 1, this.2.1 2⟩
  · obtain ⟨p, hp, hx'⟩ := h.cov x (mem_q0.2 fun i => ⟨(hx i trivial).1.le, (hx i trivial).2⟩)
    exact ⟨p, ⟨hp, hx'⟩, fun p' hp' => h.uni p' hp'.1 p hp x hp'.2 hx'⟩
  · obtain ⟨-, w', ⟨k, rfl⟩, hk⟩ := h.pure q hq; exact ⟨k, hk⟩
  · rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨i, hi⟩ := hb
      exact (hi.elim ((h.pure q hq).1.2 i).1 ((h.pure q hq).1.2 i).2).elim
    · exact hq
/-- the exact field `d15` of `Asm14R` -/
example {P₀ : Params} (h : 0 < P₀.σ) : D_15 (20 * P₀.σ) := d15 (by positivity)
#print axioms d15
end FH.K
