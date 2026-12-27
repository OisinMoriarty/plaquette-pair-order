/-
FH.KQ_Tor: tools for laws on the torus (`ZperF`), used in the reduction of D.13.3: splitting of the mass by a measurable event, measurability of the mass in the phase, removal of the tilt on the event of D.10.2 (l. 3284, last
sentence of the proof of item 2), convexity of `log Zper` in the field (l. 3280). `MeasT`: the torus potential is measurable in the times (C.0). No axioms, no `sorry`.
-/
import FH.KQ_MsT
import FH.K_D16
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.KQ
open FH FH.K Classical
local notation "er" => ENNReal.ofReal
/-- C.0 for the torus potential: measurable in the times -/
def MeasT (Ψ : ℕ → History → ℝ) (m : ℕ) : Prop := ∀ (w : Word) (k : ℕ) (ev : Fin k → FreeEvent), Measurable fun ts : Fin k → ℝ => Ψ m ⟨w, (tH w ts ev).timed m⟩
section
variable {P : Params} {Ψ : ℕ → History → ℝ} {m : ℕ}
def w0 (m : ℕ) (w : {x // x ∈ (cubeBox (m / b₀)).sites} → Letter) : Word := fun x => if h : x ∈ (cubeBox (m / b₀)).sites then w ⟨x, h⟩ else .e
/-- the integrand -/
def wT (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) (w : Word) {n : ℕ} (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) : ℝ≥0∞ :=
  if (∀ i, ∃ x h a b' a' b'', ev i = .move x h a b' a' b'' ∧ x ∈ (cubeBox (m / b₀)).sites ∧ ordMove a b' a' b'' = true) ∧ run ((tH w ts ev).timed m) w = some w then
    er ((P.τ / 2) ^ n * Real.exp (P.τ * P.μ * occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m) +
      ∑ i, b i * current P (cubeBox (m / b₀)) ev (occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m)) i + Ψ m ⟨w, (tH w ts ev).timed m⟩)) else 0
theorem timed_ofFn (w : Word) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : (tH w ts ev).timed m = chron (List.ofFn fun i => ⟨ts i, unitsT m (ev i), false⟩) := by
  unfold THist.timed tH; rw [List.map_ofFn]; rfl
theorem zperF_eq (b : V3_D) (F : THist → ℝ≥0∞) : ZperF P Ψ m b F = ∑ w : {x // x ∈ (cubeBox (m / b₀)).sites} → Letter, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
    ∫⁻ ts in simplex (cubeBox (m / b₀)) n, wT P Ψ m b (w0 m w) ev ts * F (tH (w0 m w) ts ev) := by
  unfold ZperF wT; simp only [timed_ofFn]; rfl
theorem occT_meas (w : Word) {n : ℕ} (ev : Fin n → FreeEvent) : Measurable fun ts : Fin n → ℝ => occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m) := by
  simp only [timed_eq]
  exact (sort_dm (T := fun ts : Fin n → ℝ => ts) measurable_id (symT m ev)).meas (G := fun l ts => occupation (cubeBox (m / b₀)) w (l.map (evT ts))) fun l => occ_meas _ w l
theorem wT_meas (hΨ : MeasT Ψ m) (b : V3_D) (w : Word) {n : ℕ} (ev : Fin n → FreeEvent) : Measurable (wT P Ψ m b w ev) := by
  have oc := occT_meas (m := m) w ev
  unfold wT
  refine Measurable.ite ((MeasurableSet.const _).inter ?_) (Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp (((measurable_const.mul oc).add (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)).add (hΨ w n ev))))) measurable_const
  · simp only [timed_eq, run_map]
    exact ((sort_dm (T := fun ts : Fin n → ℝ => ts) measurable_id (symT m ev)).comp fun l => runS l w).2 (some w)
  · fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact oc.sub measurable_const
/-- splitting by an event -/
theorem zper_split (hΨ : MeasT Ψ m) (b : V3_D) {E : THist → Prop} (hE : EvMeas E) : Zper P Ψ m b = ZperF P Ψ m b (ind E) + ZperF P Ψ m b (ind fun h => ¬ E h) := by
  rw [← ZperF_one, zperF_eq, zperF_eq, zperF_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← ENNReal.tsum_add]; refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]; refine tsum_congr fun ev => ?_
  have me : Measurable fun ts : Fin n → ℝ => ind E (tH (w0 m w) ts ev) := Measurable.ite (hE _ _ _) measurable_const measurable_const
  rw [← lintegral_add_left ((wT_meas hΨ b _ ev).mul me)]
  refine lintegral_congr fun ts => ?_
  rw [← mul_add]; congr 1; unfold ind; by_cases h : E (tH (w0 m w) ts ev) <;> simp [h]
/-- measurable in a parameter -/
theorem zperF_meas (hΨ : MeasT Ψ m) (b : V3_D) {F : ℝ → THist → Prop} (hF : ∀ (w : Word) (n : ℕ) (ev : Fin n → FreeEvent), MeasurableSet {z : ZT n | F z.1 (tH w z.2 ev)}) :
    Measurable fun t => ZperF P Ψ m b (ind (F t)) := by
  simp only [zperF_eq]
  refine Finset.measurable_sum _ fun w _ => Measurable.ennreal_tsum fun n => Measurable.ennreal_tsum fun ev => ?_
  have h : Measurable fun z : ZT n => wT P Ψ m b (w0 m w) ev z.2 * ind (F z.1) (tH (w0 m w) z.2 ev) :=
    ((wT_meas hΨ b _ ev).comp measurable_snd).mul (Measurable.ite (hF _ _ _) measurable_const measurable_const)
  exact h.lintegral_prod_right'
theorem cur_eq (w : Word) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : current P (cubeBox (m / b₀)) ev (occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m)) = curT P m (tH w ts ev) := by
  have e : ∀ φ : FreeEvent → ℝ, ((tH w ts ev).2.map fun e => φ e.2).sum = ∑ i, φ (ev i) := fun φ => by
    rw [tH2, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
  have k : ∀ hor : Bool, ((tH w ts ev).2.map fun e => match e.2 with
      | .move _ h' a _ a' _ => if h' = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
      | .pin .. => 0).sum = ∑ i, match ev i with
      | .move _ h a _ a' _ => if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
      | .pin .. => 0 := fun hor => e fun e => match e with
      | .move _ h a _ a' _ => if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
      | .pin .. => 0
  funext i; fin_cases i
  · exact (k true).symm
  · exact (k false).symm
  · rfl
/-- the tilt is removed where it is bounded -/
theorem untilt (b : V3_D) {E : THist → Prop} {C : ℝ} (h : ∀ x, E x → dot3_D b (curT P m x) ≤ C) : ZperF P Ψ m b (ind E) ≤ er (Real.exp C) * ZperF P Ψ m 0 (ind E) := by
  rw [zperF_eq, zperF_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← ENNReal.tsum_mul_left]; refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]; refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ts => ?_
  unfold ind
  by_cases hE : E (tH (w0 m w) ts ev)
  · simp only [hE, if_true, mul_one]
    have hc := h _ hE
    unfold wT; rw [cur_eq]
    split_ifs
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have t0 : 0 ≤ (P.τ / 2) ^ n := pow_nonneg (by linarith [P.hτ]) _
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) t0
      unfold dot3_D at hc
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]; linarith
    · simp
  · simp [hE]
/-- convexity in the field, in the form with upper bounds -/
theorem zper_cvx (hΨ : MeasT Ψ m) {x y : V3_D} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) {A B : ℝ}
    (h1 : Zper P Ψ m x ≤ er (Real.exp A)) (h2 : Zper P Ψ m y ≤ er (Real.exp B)) : Zper P Ψ m (α • x + β • y) ≤ er (Real.exp (α * A + β * B)) := by
  rw [← ZperF_one] at h1 h2 ⊢
  set c := er (Real.exp (α * A + β * B)) with hc
  set a := er (α * Real.exp (-A)) with haa
  set b := er (β * Real.exp (-B)) with hbb
  have key : ZperF P Ψ m (α • x + β • y) (fun _ => 1) ≤ c * (a * ZperF P Ψ m x (fun _ => 1) + b * ZperF P Ψ m y (fun _ => 1)) := by
    simp only [zperF_eq, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun ev => ?_
    have mm := fun z => wT_meas (P := P) hΨ z (w0 m w) ev
    rw [← lintegral_const_mul _ (mm x), ← lintegral_const_mul _ (mm y), ← lintegral_add_left ((mm x).const_mul _), ← lintegral_const_mul _ (((mm x).const_mul _).add ((mm y).const_mul _))]
    refine lintegral_mono fun ts => ?_
    dsimp only
    unfold wT
    split_ifs with h
    · have k0 : 0 ≤ (P.τ / 2) ^ n := pow_nonneg (by linarith [P.hτ]) _
      rw [haa, hbb, hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (exp_cvx ha hb hab k0))
      congr 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      linear_combination (-(P.τ * P.μ * occupation (cubeBox (m / b₀)) (w0 m w) ((tH (w0 m w) ts ev).timed m)) - Ψ m ⟨w0 m w, (tH (w0 m w) ts ev).timed m⟩) * hab
    · exact zero_le _
  refine key.trans ?_
  have u1 : a * ZperF P Ψ m x (fun _ => 1) ≤ er α := by
    refine (mul_le_mul_left' h1 _).trans (le_of_eq ?_)
    rw [haa, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  have u2 : b * ZperF P Ψ m y (fun _ => 1) ≤ er β := by
    refine (mul_le_mul_left' h2 _).trans (le_of_eq ?_)
    rw [hbb, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  calc _ ≤ c * (er α + er β) := mul_le_mul_left' (add_le_add u1 u2) _
    _ = c := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, mul_one]
end
/-! ## Markov and Fubini over phases -/
theorem ico_split {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c) (M : ℕ) : ∑ l ∈ Finset.range M, ∫⁻ t in Set.Ico 0 c, f (t + l * c) = ∫⁻ t in Set.Ico 0 (M * c), f t := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have e : Set.Ico 0 (((M + 1 : ℕ) : ℝ) * c) = Set.Ico 0 (M * c) ∪ Set.Ico (M * c) ((M + 1 : ℕ) * c) := (Set.Ico_union_Ico_eq_Ico (by positivity) (by push_cast; nlinarith)).symm
    rw [e, lintegral_union measurableSet_Ico (Set.disjoint_left.2 fun x h h' => absurd h.2 (not_lt.2 h'.1))]
    congr 1
    have mp := (measurePreserving_add_right volume ((M : ℝ) * c)).setLIntegral_comp_preimage (measurableSet_Ico (a := (M : ℝ) * c) (b := ((M + 1 : ℕ) : ℝ) * c)) hf
    rw [← mp]
    congr 2
    ext t; simp only [Set.mem_preimage, Set.mem_Ico]; push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
/-- the phases at which every placement of one residue class is bad are few -/
theorem phases {F : ℕ → ℕ → ℝ → ℝ≥0∞} (hF : ∀ i j, Measurable (F i j)) {q M : ℕ} {r1 r2 : ℕ} (h1 : r1 < q) (h2 : r2 < q) {c : ℝ} (hc : 0 < c) (τ : ℝ≥0∞) :
    MeasurableSet {θ | ∀ i < M, ∀ j < M, ∀ l < M, τ < F (r1 + q * i) (r2 + q * j) (θ + l * c)} ∧
    (M : ℝ≥0∞) ^ 3 * τ * volume ({θ | ∀ i < M, ∀ j < M, ∀ l < M, τ < F (r1 + q * i) (r2 + q * j) (θ + l * c)} ∩ Set.Ico 0 c) ≤
      ∑ i ∈ Finset.range (q * M), ∑ j ∈ Finset.range (q * M), ∫⁻ t in Set.Ico (0 : ℝ) (M * c), F i j t := by
  set S := {θ | ∀ i < M, ∀ j < M, ∀ l < M, τ < F (r1 + q * i) (r2 + q * j) (θ + l * c)} with hS
  have mS : MeasurableSet S := by
    simp only [hS, Set.setOf_forall]
    exact .iInter fun i => .iInter fun _ => .iInter fun j => .iInter fun _ => .iInter fun l => .iInter fun _ => measurableSet_lt measurable_const ((hF _ _).comp (measurable_id.add_const _))
  refine ⟨mS, ?_⟩
  have s1 : (M : ℝ≥0∞) ^ 3 * τ * volume (S ∩ Set.Ico 0 c) ≤ ∫⁻ θ in Set.Ico 0 c, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, F (r1 + q * i) (r2 + q * j) (θ + l * c) := by
    rw [← setLIntegral_const, ← lintegral_indicator (mS.inter measurableSet_Ico), ← lintegral_indicator measurableSet_Ico]
    refine lintegral_mono fun θ => ?_
    by_cases h : θ ∈ S ∩ Set.Ico 0 c
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.2]
      calc (M : ℝ≥0∞) ^ 3 * τ = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, τ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => (h.1 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) l (Finset.mem_range.1 hl)).le
    · rw [Set.indicator_of_notMem h]; exact zero_le _
  refine s1.trans ?_
  have mm : ∀ i j l, Measurable fun θ : ℝ => F (r1 + q * i) (r2 + q * j) (θ + (l : ℕ) * c) := fun i j l => (hF _ _).comp (measurable_id.add_const _)
  rw [lintegral_finset_sum _ fun i _ => Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun l _ => mm i j l]
  have inj : ∀ {r : ℕ} (hr : r < q) (g : ℕ → ℝ≥0∞), ∑ i ∈ Finset.range M, g (r + q * i) ≤ ∑ i ∈ Finset.range (q * M), g i := fun {r} hr g => by
    rw [← Finset.sum_image (f := g) (g := fun i => r + q * i) (s := Finset.range M) (fun a _ b _ h => by
      have h' : r + q * a = r + q * b := h
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h'))]
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at *
    calc r + q * i < q + q * i := by omega
      _ = q * (i + 1) := by ring
      _ ≤ q * M := Nat.mul_le_mul_left _ hi
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (inj h1 fun i => ∑ j ∈ Finset.range (q * M), ∫⁻ t in Set.Ico (0 : ℝ) (M * c), F i j t)
  rw [lintegral_finset_sum _ fun j _ => Finset.measurable_sum _ fun l _ => mm i j l]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (inj h2 fun j => ∫⁻ t in Set.Ico (0 : ℝ) (M * c), F (r1 + q * i) j t)
  rw [lintegral_finset_sum _ fun l _ => mm i j l, ico_split (hF _ _) hc]
end FH.KQ
#print axioms FH.KQ.phases
#print axioms FH.KQ.zper_cvx
