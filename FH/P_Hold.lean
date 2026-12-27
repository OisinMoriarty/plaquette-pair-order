/-
FH.P_Hold: **Hölder in the field.** `holZ_all : HolZ M` (field `core.holZ`) and `cvxT_all : CvxT M` (field `core.cvxT`) for EVERY model `M`; `Zper_fin`, `Zper_pos`: at `g = 0`, `s = 0` the
periodic kernel is finite and positive for every potential with (A1); `cvx3`: `log Z_d^+` is convex in `(b,v)` (second clause of the field `core.facts`). No axioms, no `sorry`.
-/
import FH.P_MeasG
import FH.X_GB
import FH.DR_Upper
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH
local notation "er" => ENNReal.ofReal
section hol
variable {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1)
include ha hb hab
lemma hol_int {X : Type} [MeasurableSpace X] (μ : Measure X) {f g h : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (H : ∀ x, h x ≤ f x ^ α * g x ^ β) : ∫⁻ x, h x ∂μ ≤ (∫⁻ x, f x ∂μ) ^ α * (∫⁻ x, g x ∂μ) ^ β :=
  (lintegral_mono H).trans (ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable ha.le hb.le hab)
lemma hol_sum {ι : Type} {f g h : ι → ℝ≥0∞} (H : ∀ x, h x ≤ f x ^ α * g x ^ β) : ∑' x, h x ≤ (∑' x, f x) ^ α * (∑' x, g x) ^ β := by
  letI : MeasurableSpace ι := ⊤
  have := hol_int ha hb hab (Measure.count : Measure ι) (f := f) (g := g) (h := h) measurable_from_top measurable_from_top H
  rwa [lintegral_count, lintegral_count, lintegral_count] at this
lemma hol_pt (A c X Y F : ℝ) : er (A * Real.exp (c + (α * X + β * Y) + F)) ≤ er (A * Real.exp (c + X + F)) ^ α * er (A * Real.exp (c + Y + F)) ^ β := by
  rcases le_or_gt A 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le)]; exact zero_le _
  · have p1 : 0 < A * Real.exp (c + X + F) := by positivity
    have p2 : 0 < A * Real.exp (c + Y + F) := by positivity
    rw [ENNReal.ofReal_rpow_of_pos p1, ENNReal.ofReal_rpow_of_pos p2, ← ENNReal.ofReal_mul (Real.rpow_nonneg p1.le _)]
    refine le_of_eq (congrArg _ ?_)
    rw [Real.mul_rpow h.le (Real.exp_pos _).le, Real.mul_rpow h.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    have : A ^ α * Real.exp ((c + X + F) * α) * (A ^ β * Real.exp ((c + Y + F) * β)) = (A ^ α * A ^ β) * (Real.exp ((c + X + F) * α) * Real.exp ((c + Y + F) * β)) := by ring
    rw [this, ← Real.rpow_add h, hab, Real.rpow_one, ← Real.exp_add]; congr 2
    have : β = 1 - α := by linarith
    rw [this]; ring
/-- **field `core.holZ`** for every model -/
theorem holZ_aux [FHGR.U.Item3] (M : FHG.Model) (F : FHG.Fix3) (q : FHG.Par) (μ m D z0 : ℝ) (Q : Box) (lam : Record) (x y : Fin 3 → ℝ) (hΦ : FHG.PotOkM q.ε₀ (FHG.Pref M F q μ D)) :
    FHG.Zu M F q μ m D z0 (fun i => α * x i + β * y i) .open_ Q lam (fun _ => 1) ≤
      FHG.Zu M F q μ m D z0 x .open_ Q lam (fun _ => 1) ^ α * FHG.Zu M F q μ m D z0 y .open_ Q lam (fun _ => 1) ^ β := by
  unfold FHG.Zu FHG.ZoF FHG.kernelF
  simp only [mul_one]
  refine hol_sum ha hb hab fun n => hol_sum ha hb hab fun ev => hol_int ha hb hab _ (weight_meas hΦ _ _ _ _ _ _ _ _ _) (weight_meas hΦ _ _ _ _ _ _ _ _ _) fun ts => ?_
  unfold weight; dsimp only
  split_ifs with h
  · have e : ∀ c : Fin 3 → ℝ, ∑ i, (α * x i + β * y i) * c i = α * ∑ i, x i * c i + β * ∑ i, y i * c i := fun c => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; exact hol_pt ha hb hab _ _ _ _ _
  · exact zero_le _
end hol
theorem holZ_all [FHGR.U.Item3] (M : FHG.Model) : FHGR.U.X.HolZ M := fun F q μ m D z0 Q lam x y α β hΦ ha hb hab => holZ_aux ha hb hab M F q μ m D z0 Q lam x y hΦ.toPotOkM

/-! ## the torus -/
section tor
variable {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) (P : Params) (g : ℝ) (d J : ℕ) (w : Word)
/-- the history on the torus without graph -/
def TH (d J : ℕ) (w : Word) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : FHG.THist := ⟨d, J, w, .empty, ⟨n, ts, ev⟩⟩
lemma base_tame {n : ℕ} (ev : Fin n → FreeEvent) : TameA fun ts : Fin n → ℝ => (TH d J w ts ev).base := (TameA.const _).append (TameA.ofFn fun i => ((ev i).units, (ev i).isPin))
lemma acts_tame {n : ℕ} (ev : Fin n → FreeEvent) : TameA fun ts : Fin n → ℝ => (TH d J w ts ev).acts := ((TameA.const _).append (TameA.ofFn fun i => (FHG.tunits d (ev i), (ev i).isPin))).chron
lemma lift_tame {X : Type} [MeasurableSpace X] {L : X → List Timed} (h : TameA L) : ∃ L' : X → List Timed, TameA L' ∧ ∀ x, FHG.liftH d J w (L x) = ⟨w, L' x⟩ := by
  classical
  refine ⟨_, (TameA.flat (FHG.cps 3) (L := fun c x => if c.2.2 < -2 ∨ 2 < c.2.2 then [] else (L x).map fun a => ⟨a.t + c.2.2 * J, (a.us.map (FHG.shU d c)).filter (fun u => decide (FHG.winS d u.x)), a.pin⟩) fun c _ => ?_).chron, fun x => rfl⟩
  by_cases hc : c.2.2 < -2 ∨ 2 < c.2.2
  · simp only [if_pos hc]; exact TameA.const []
  · simp only [if_neg hc]; exact h.shift _ fun us => (us.map (FHG.shU d c)).filter fun u => decide (FHG.winS d u.x)
open Classical in
/-- coefficient of the term `X` on the torus -/
def cT (d J : ℕ) (X : Finset Cell) : ℝ := if X.Nonempty ∧ 4 * cdiam X < min d J then ((X ∩ FHG.tcells d J).card : ℝ) / X.card else 0
lemma cT_le (X : Finset Cell) : |cT d J X| ≤ 1 := by
  unfold cT; split_ifs with h
  · rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (by positivity)
  · simp
lemma cT_mem (X : Finset Cell) (h : cT d J X ≠ 0) : ∃ z ∈ FHG.tcells d J, z ∈ X := by
  by_contra hc; push_neg at hc
  refine h ?_; unfold cT
  have : X ∩ FHG.tcells d J = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => hc z (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
  rw [this]; simp
lemma PhiT_eq (l : List Timed) (m : FHG.Marks) : FHG.PhiT Φ d J w l m = ∑' X, cT d J X * Φ X (FHG.liftH d J w l) (FHG.liftM d J m) := by
  unfold FHG.PhiT cT; exact tsum_congr fun X => by split_ifs <;> simp
include hΦ
lemma PhiT_meas {X : Type} [MeasurableSpace X] {L : X → List Timed} (h : TameA L) (m : FHG.Marks) : Measurable fun x => FHG.PhiT Φ d J w (L x) m := by
  simp only [PhiT_eq]
  obtain ⟨L', h', e⟩ := lift_tame d J w h
  simp only [e]
  exact meas_tsum (fun Y => (h'.phi hΦ Y w _).const_mul _) fun x => sum_ok hΦ (FHG.tcells d J) _ _ _ (cT_le d J) fun Y _ h0 => cT_mem d J Y h0
lemma PhiT_bd (l : List Timed) (m : FHG.Marks) : |FHG.PhiT Φ d J w l m| ≤ (FHG.tcells d J).card * ε₀ := by
  obtain ⟨B0, -, H⟩ := sum_bd hΦ
  rw [PhiT_eq]
  have c0 : cT d J ∅ = 0 := by unfold cT; rw [if_neg]; rintro ⟨h, -⟩; exact Finset.not_nonempty_empty h
  have S := sum_ok hΦ (FHG.tcells d J) (FHG.liftH d J w l) (FHG.liftM d J m) _ (cT_le d J) fun Y _ h0 => cT_mem d J Y h0
  have H' := H (FHG.tcells d J) (FHG.liftH d J w l) (FHG.liftM d J m) _ (cT_le d J) fun Y _ h0 => cT_mem d J Y h0
  rw [if_pos c0, zero_add] at H'
  have a : Summable fun X => ‖cT d J X * Φ X (FHG.liftH d J w l) (FHG.liftM d J m)‖ := S.norm
  exact (norm_tsum_le_tsum_norm a).trans (a.tsum_le_of_sum_le H')
/-- **the torus weight is measurable in the times** -/
theorem weightT_meas (y : FHG.Fld) {n : ℕ} (ev : Fin n → FreeEvent) : Measurable fun ts : Fin n → ℝ => FHG.weightT P g y Φ (TH d J w ts ev) := by
  classical
  have hA := acts_tame d J w ev
  have hO : Measurable fun ts : Fin n → ℝ => (TH d J w ts ev).occ := hA.occ w (fun v => (count (FHG.tbox d 1).sites v : ℝ)) 0 J
  have hE : Measurable fun ts : Fin n → ℝ => P.τ * P.μ * (TH d J w ts ev).occ + ∑ i, y.vec i * current P (FHG.tbox d J) ev (TH d J w ts ev).occ i + FHG.PhiT Φ d J w (TH d J w ts ev).base FHG.Graph.empty.marks := ?_
  · unfold FHG.weightT
    have h2 : Measurable fun ts : Fin n → ℝ => er ((∏ i, amplitude P g (ev i)) * Real.exp (P.τ * P.μ * (TH d J w ts ev).occ + ∑ i, y.vec i * current P (FHG.tbox d J) ev (TH d J w ts ev).occ i + FHG.PhiT Φ d J w (TH d J w ts ev).base FHG.Graph.empty.marks)) *
        ∏ i, er (1 + y.s * FHG.skw y.hor (ev i)) := (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp hE).const_mul _)).mul measurable_const
    refine Measurable.ite ?_ h2 measurable_const
    exact (MeasurableSet.const (∀ i, FHG.okT d (ev i))).inter (measurableSet_setOf.mpr (hA.run w fun o => ∃ v, o = some v ∧ ∀ x ∈ (FHG.tbox d 1).sites, v x = w x))
  · refine ((hO.const_mul _).add (Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _)).add (PhiT_meas hΦ d J w (base_tame d J w ev) _)
    unfold current; fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact hO.sub_const _
/-! ## finiteness and positivity -/
omit hΦ
lemma cnt_bd (R : Finset Site) (v : Word) : |(count R v : ℝ)| ≤ 2 * R.card := by
  have h : ∀ a : Letter, 0 ≤ a.n ∧ a.n ≤ 2 := fun a => by cases a <;> decide
  have h0 : 0 ≤ count R v := Finset.sum_nonneg fun x _ => (h _).1
  have h1 : count R v ≤ 2 * R.card := (Finset.sum_le_sum fun x _ => (h (v x)).2).trans_eq (by rw [Finset.sum_const]; simp [mul_comm])
  rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h1
lemma occ_bd {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : |(TH d J w ts ev).occ| ≤ 2 * (FHG.tbox d 1).sites.card * J := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (J:ℝ)) (C := 2 * (FHG.tbox d 1).sites.card) (f := fun t => (count (FHG.tbox d 1).sites (wordAt w (TH d J w ts ev).acts t) : ℝ)) fun t _ => cnt_bd _ _
  rwa [sub_zero, abs_of_nonneg (Nat.cast_nonneg J)] at this
lemma disp_bd {n : ℕ} (ev : Fin n → FreeEvent) (hor : Bool) : |∑ i, (match ev i with
    | .move _ h a _ a' _ => if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
    | .pin .. => 0 : ℝ)| ≤ 2 * n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun i _ => ?_).trans_eq (by rw [Finset.sum_const]; simp [mul_comm]))
  cases ev i with
  | move x h a b a' b' =>
    dsimp only; split_ifs
    · have : |a.n - a'.n| ≤ 2 := by cases a <;> cases a' <;> decide
      exact_mod_cast this
    · simp
  | pin x a a' => simp
/-- the events of the torus -/
def evs (d : ℕ) : Finset FreeEvent := ((FHG.tbox d 1).sites ×ˢ (Finset.univ : Finset (Bool × Letter × Letter × Letter × Letter))).image (fun p => .move p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∪
  ((FHG.tbox d 1).sites ×ˢ (Finset.univ : Finset (Letter × Letter))).image (fun p => .pin p.1 p.2.1 p.2.2)
lemma evs_mem {e : FreeEvent} (h : FHG.okT d e) : e ∈ evs d := by
  unfold evs
  cases e with
  | move x h' a b a' b' => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, h', a, b, a', b'), Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, rfl⟩)
  | pin x a a' => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, a, a'), Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, rfl⟩)
include hΦ
/-- bound of the weight, uniform in the times -/
lemma weightT_bd (z : Fin 3 → ℝ) : ∃ A B : ℝ, 0 ≤ A ∧ ∀ (w : Word) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), FHG.weightT P g (FHG.Fld.of z) Φ (TH d J w ts ev) ≤ er (Real.exp B * A ^ n) := by
  classical
  set N : ℝ := 2 * (FHG.tbox d 1).sites.card * J with hN
  set a : ℝ := |P.τ / 2| + |Real.sqrt 2 * g * P.τ| with ha
  refine ⟨a * Real.exp (2 * |z 0| + 2 * |z 1|), |P.τ * P.μ| * N + |z 2| * (N + |P.ν * (FHG.tbox d J).vol|) + (FHG.tcells d J).card * ε₀, by positivity, fun w n ts ev => ?_⟩
  have a0 : 0 ≤ a := by positivity
  unfold FHG.weightT
  split_ifs with h
  · have sk : FHG.skewF (FHG.Fld.of z) (TH d J w ts ev).fl = 1 := by
      unfold FHG.skewF FHG.Fld.of; refine Finset.prod_eq_one fun i _ => ?_
      dsimp only; rw [zero_mul, add_zero]; exact ENNReal.ofReal_one
    rw [sk, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have p1 : ∏ i, amplitude P g (ev i) ≤ a ^ n := by
      refine (le_abs_self _).trans ?_
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) (g := fun _ => a) fun i _ => ?_).trans_eq (by rw [Finset.prod_const]; simp)
      cases ev i with
      | move x h a b a' b' => exact le_add_of_nonneg_right (abs_nonneg _)
      | pin x a a' => exact le_add_of_nonneg_left (abs_nonneg _)
    have o := occ_bd d J w ts ev
    rw [← hN] at o
    have e1 : P.τ * P.μ * (TH d J w ts ev).occ ≤ |P.τ * P.μ| * N := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left o (abs_nonneg _))
    have mu : ∀ {x y c : ℝ}, |y| ≤ c → x * y ≤ |x| * c := fun {x y c} hy => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    have e2 : ∑ i, (FHG.Fld.of z).vec i * current P (FHG.tbox d J) ev (TH d J w ts ev).occ i ≤ |z 0| * (2 * n) + |z 1| * (2 * n) + |z 2| * (N + |P.ν * (FHG.tbox d J).vol|) := by
      rw [Fin.sum_univ_three]
      exact add_le_add (add_le_add (mu (disp_bd ev true)) (mu (disp_bd ev false))) (mu ((abs_sub _ _).trans (add_le_add_right o _)))
    have e3 := (abs_le.mp (PhiT_bd hΦ d J w (TH d J w ts ev).base FHG.Graph.empty.marks)).2
    have ex : Real.exp (P.τ * P.μ * (TH d J w ts ev).occ + ∑ i, (FHG.Fld.of z).vec i * current P (FHG.tbox d J) ev (TH d J w ts ev).occ i + FHG.PhiT Φ d J w (TH d J w ts ev).base FHG.Graph.empty.marks) ≤
        Real.exp (|P.τ * P.μ| * N + |z 2| * (N + |P.ν * (FHG.tbox d J).vol|) + (FHG.tcells d J).card * ε₀) * Real.exp (2 * |z 0| + 2 * |z 1|) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [mul_pow]
    refine (mul_le_mul p1 ex (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  · exact zero_le _
/-- **the periodic kernel is finite** -/
theorem Zper_fin (z : Fin 3 → ℝ) : FHG.Zper P g (FHG.Fld.of z) Φ d J ≠ ⊤ := by
  classical
  obtain ⟨A, B, A0, H⟩ := weightT_bd hΦ P g d J z
  unfold FHG.Zper FHG.ZT
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun w0 _ => ?_)
  set w := FHG.perW w0
  set l := (FHG.tbox d J).len
  have l0 : 0 < l := (FHG.tbox d J).hlen
  have b1 : ∀ (n : ℕ) (ev : Fin n → FreeEvent), ∫⁻ ts in simplex (FHG.tbox d J) n, FHG.weightT P g (FHG.Fld.of z) Φ (TH d J w ts ev) * 1 ≤ er (Real.exp B * A ^ n) * er (l ^ n / n.factorial) := fun n ev => by
    refine (lintegral_mono fun ts => (mul_one _).le.trans (H w n ts ev)).trans ?_
    rw [setLIntegral_const]; exact mul_le_mul_left' (FH.DR.simplex_vol _ n) _
  have b2 : ∀ n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, FHG.weightT P g (FHG.Fld.of z) Φ (TH d J w ts ev) * 1 ≤ er (Real.exp B * (((evs d).card * A * l) ^ n / n.factorial)) := fun n => by
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => evs d) fun ev hev => ?_]
    · refine (Finset.sum_le_sum fun ev _ => b1 n ev).trans ?_
      rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; rw [mul_pow, mul_pow]; ring
    · have : ¬ ∀ i, FHG.okT d (ev i) := fun h => hev (Fintype.mem_piFinset.mpr fun i => evs_mem d (h i))
      refine (lintegral_congr fun ts => ?_).trans lintegral_zero
      unfold FHG.weightT; rw [if_neg fun h => this h.1, zero_mul]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum b2)
  exact ((Real.summable_pow_div_factorial _).mul_left _).tsum_ofReal_ne_top
omit hΦ in
/-- the empty history -/
theorem Zper_pos (z : Fin 3 → ℝ) : FHG.Zper P g (FHG.Fld.of z) Φ d J ≠ 0 := by
  classical
  unfold FHG.Zper FHG.ZT
  refine mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; simp [FHG.Graph.empty]; positivity) ?_
  intro h
  have h1 := (Finset.sum_eq_zero_iff.mp h) (fun _ => .e) (Finset.mem_univ _)
  have h2 := ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp h1 0) Fin.elim0
  set w := FHG.perW (d := d) fun _ => Letter.e
  have k : ∀ ts : Fin 0 → ℝ, FHG.weightT P g (FHG.Fld.of z) Φ (TH d J w ts Fin.elim0) * 1 = FHG.weightT P g (FHG.Fld.of z) Φ (TH d J w Fin.elim0 Fin.elim0) := fun ts => by rw [mul_one, Subsingleton.elim ts Fin.elim0]
  have v : volume (simplex (FHG.tbox d J) 0) = 1 := by
    have : simplex (FHG.tbox d J) 0 = Set.univ := Set.eq_univ_of_forall fun ts => ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [this, volume_pi, Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have h3 : ∫⁻ ts in simplex (FHG.tbox d J) 0, FHG.weightT P g (FHG.Fld.of z) Φ (TH d J w ts Fin.elim0) * 1 = 0 := h2
  rw [lintegral_congr fun ts => k ts] at h3
  rw [setLIntegral_const, v, mul_one] at h3
  revert h3; unfold FHG.weightT
  have ac : (TH d J w (Fin.elim0 : Fin 0 → ℝ) Fin.elim0).acts = [] := by unfold FHG.THist.acts FHG.THist.nodes TH; simp [chron, FHG.Graph.empty]
  rw [if_pos ⟨fun i => i.elim0, w, by rw [ac]; rfl, fun x _ => rfl⟩]
  refine mul_ne_zero ?_ ?_
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]; show 0 < (∏ i : Fin 0, _) * _; rw [Fin.prod_univ_zero, one_mul]; exact Real.exp_pos _
  · show ∏ i : Fin 0, _ ≠ (0:ℝ≥0∞); rw [Fin.prod_univ_zero]; exact one_ne_zero
/-- Hölder for the periodic kernel -/
theorem Zper_hol (x y : Fin 3 → ℝ) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1) :
    FHG.Zper P g (FHG.Fld.of fun i => α * x i + β * y i) Φ d J ≤ FHG.Zper P g (FHG.Fld.of x) Φ d J ^ α * FHG.Zper P g (FHG.Fld.of y) Φ d J ^ β := by
  classical
  have c2 : ∀ x : Fin 3 → ℝ, FHG.Zper P g (FHG.Fld.of x) Φ d J = ∑' w : Fin d × Fin d → Letter, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, FHG.weightT P g (FHG.Fld.of x) Φ (TH d J (FHG.perW w) ts ev) := fun x => by
    unfold FHG.Zper FHG.ZT
    rw [show FHG.er (g ^ (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card * Real.exp (FHG.edgeXT .empty (FHG.Fld.of x).vec)) = 1 by simp [FHG.edgeXT, FHG.Graph.empty], one_mul, tsum_fintype]
    simp only [mul_one]; rfl
  rw [c2, c2, c2]
  refine hol_sum ha hb hab fun w0 => hol_sum ha hb hab fun n => hol_sum ha hb hab fun ev => hol_int ha hb hab _ (weightT_meas hΦ _ _ _ _ _ _ _) (weightT_meas hΦ _ _ _ _ _ _ _) fun ts => ?_
  have sk : ∀ z, FHG.skewF (FHG.Fld.of z) (TH d J (FHG.perW w0) ts ev).fl = 1 := fun z => by
    unfold FHG.skewF FHG.Fld.of; refine Finset.prod_eq_one fun i _ => ?_
    dsimp only; rw [zero_mul, add_zero]; exact ENNReal.ofReal_one
  unfold FHG.weightT
  split_ifs with h
  · rw [sk, sk, sk, mul_one, mul_one, mul_one]
    have e : ∀ c : Fin 3 → ℝ, ∑ i, (FHG.Fld.of fun i => α * x i + β * y i).vec i * c i = α * ∑ i, (FHG.Fld.of x).vec i * c i + β * ∑ i, (FHG.Fld.of y).vec i * c i := fun c => by
      simp only [Fin.sum_univ_three]
      show (α * x 0 + β * y 0) * c 0 + (α * x 1 + β * y 1) * c 1 + (α * x 2 + β * y 2) * c 2 = α * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) + β * (y 0 * c 0 + y 1 * c 1 + y 2 * c 2); ring
    rw [e]; exact hol_pt ha hb hab _ _ _ _ _
  · exact zero_le _
/-- `log Z_per` is convex in `(b,v)` -/
theorem Zper_cvx (V : ℝ) (hV : 0 ≤ V) : ConvexOn ℝ Set.univ fun z : Fin 3 → ℝ => Real.log (FHG.Zper P g (FHG.Fld.of z) Φ d J).toReal / V := by
  have pos : ∀ z : Fin 3 → ℝ, 0 < (FHG.Zper P g (FHG.Fld.of z) Φ d J).toReal := fun z => ENNReal.toReal_pos (Zper_pos P g d J z) (Zper_fin hΦ P g d J z)
  refine convexOn_iff_forall_pos.mpr ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
  have h := Zper_hol hΦ P g d J x y ha hb hab
  have f1 := ENNReal.rpow_ne_top_of_nonneg ha.le (Zper_fin hΦ P g d J x)
  have f2 := ENNReal.rpow_ne_top_of_nonneg hb.le (Zper_fin hΦ P g d J y)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top f1 f2) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h'
  have l := Real.log_le_log (pos _) h'
  rw [Real.log_mul (Real.rpow_pos_of_pos (pos x) _).ne' (Real.rpow_pos_of_pos (pos y) _).ne', Real.log_rpow (pos x), Real.log_rpow (pos y)] at l
  show Real.log (FHG.Zper P g (FHG.Fld.of fun i => α * x i + β * y i) Φ d J).toReal / V ≤ α * (_ / V) + β * (_ / V)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right l hV
end tor
/-- second clause of `core.facts`, for every model -/
theorem cvx3 (M : FHG.Model) (F : FHG.Fix3) (q : FHG.Par) (μ m : ℝ) (d J : ℕ) (hΦ : FHG.PotOkM q.ε₀ (FHG.Pref M F q μ d)) : ConvexOn ℝ Set.univ (FHG.Pp M F q μ m d J) :=
  Zper_cvx hΦ _ _ _ _ _ (by unfold FHG.tvol; positivity)
/-- **field `core.cvxT`** for every model -/
theorem cvxT_all [FHGR.U.Item3] (M : FHG.Model) : FHGR.U.CvxT M := fun F hF hτ => ⟨⟨0, fun _ _ _ _ => 0, 1, one_pos⟩, fun q hq μ m d z hd hΦ => by
  have h := (cvx3 M F q μ m d d hΦ.toPotOkM).comp_linearMap (LinearMap.toSpanSingleton ℝ (Fin 3 → ℝ) z)
  exact h⟩
end FH.P
#print axioms FH.P.holZ_all
#print axioms FH.P.weightT_meas
#print axioms FH.P.PhiT_bd
#print axioms FH.P.cvxT_all
#print axioms FH.P.Zper_fin
