/-
FH.K_DC: dyadic cubes for Lemma D.15: subcubes, the number of cubes of one level that meet a plane, partial solutions `Sol` on a cube and how they are put together. No axioms, no `sorry`.
-/
import FH.K_DB
open MeasureTheory Filter Topology
noncomputable section
namespace FH.K
open FH

abbrev Cu := ℕ × ℕ × ℕ × ℕ
def ix (q : Cu) : Fin 3 → ℕ := ![q.2.1, q.2.2.1, q.2.2.2]
def mkC (j : ℕ) (k : Fin 3 → ℕ) : Cu := (j, k 0, k 1, k 2)
theorem ix_mk (j : ℕ) (k : Fin 3 → ℕ) : ix (mkC j k) = k := by ext i; fin_cases i <;> rfl
theorem cu_ext {p q : Cu} (h : p.1 = q.1) (h' : ∀ i, ix p i = ix q i) : p = q := by
  have a := h' 0; have b := h' 1; have c := h' 2
  obtain ⟨p1, p2, p3, p4⟩ := p; obtain ⟨q1, q2, q3, q4⟩ := q
  simp only [ix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a b c h
  subst h a b c; rfl
theorem two_pos' (j : ℕ) : (0 : ℝ) < 2 ^ j := by positivity
theorem mem_dy {q : Cu} {x : V3_D} : x ∈ dyCube q ↔ ∀ i, (ix q i : ℝ) / 2 ^ q.1 ≤ x i ∧ x i < (ix q i + 1 : ℝ) / 2 ^ q.1 := by
  unfold dyCube ix; simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
theorem mem_dy' {q : Cu} {x : V3_D} : x ∈ dyCube q ↔ ∀ i, 0 ≤ x i ∧ ⌊x i * 2 ^ q.1⌋₊ = ix q i := by
  rw [mem_dy]
  refine forall_congr' fun i => ?_
  have h := two_pos' q.1
  rw [div_le_iff₀ h, lt_div_iff₀ h]
  constructor
  · rintro ⟨a, b⟩
    have p : 0 ≤ x i := by
      have : (0 : ℝ) ≤ x i * 2 ^ q.1 := (Nat.cast_nonneg _).trans a
      exact nonneg_of_mul_nonneg_left this h
    exact ⟨p, (Nat.floor_eq_iff (by positivity)).2 ⟨a, b⟩⟩
  · rintro ⟨p, e⟩
    exact (Nat.floor_eq_iff (by positivity)).1 e
def vd (q : Cu) : Prop := ∀ i, ix q i < 2 ^ q.1
/-- valid, and not in the outer layer -/
def nb (q : Cu) : Prop := vd q ∧ ∀ i, ix q i ≠ 0 ∧ ix q i ≠ 2 ^ q.1 - 1
def lev (J : ℕ) : Finset Cu := (Fintype.piFinset fun _ : Fin 3 => Finset.range (2 ^ J)).image (mkC J)
theorem mem_lev {J : ℕ} {q : Cu} : q ∈ lev J ↔ q.1 = J ∧ vd q := by
  unfold lev vd
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨k, h, rfl⟩; exact ⟨rfl, fun i => by rw [ix_mk]; exact h i⟩
  · rintro ⟨rfl, h⟩; exact ⟨ix q, h, cu_ext rfl fun i => by rw [ix_mk]⟩
theorem card_lev (J : ℕ) : (lev J).card ≤ 8 ^ J := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]; simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm, pow_mul]; norm_num
def corner (q : Cu) : V3_D := fun i => (ix q i : ℝ) / 2 ^ q.1
theorem corner_mem (q : Cu) : corner q ∈ dyCube q := mem_dy.2 fun i => ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (two_pos' _)⟩
def cuOf (J : ℕ) (x : V3_D) : Cu := mkC J fun i => ⌊x i * 2 ^ J⌋₊
theorem cuOf_mem {J : ℕ} {x : V3_D} (h : ∀ i, 0 ≤ x i) : x ∈ dyCube (cuOf J x) := mem_dy'.2 fun i => ⟨h i, by unfold cuOf; rw [ix_mk]; rfl⟩
theorem dy_uniq {p p' : Cu} (h : p.1 = p'.1) {x : V3_D} (a : x ∈ dyCube p) (b : x ∈ dyCube p') : p = p' :=
  cu_ext h fun i => by rw [← (mem_dy'.1 a i).2, ← (mem_dy'.1 b i).2, h]
theorem fl_div (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌊a / n⌋₊ = ⌊a⌋₊ / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt 0 a with h | h
  · rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ n0, div_lt_iff₀ n0]
    constructor
    · refine le_trans ?_ (Nat.floor_le h); exact_mod_cast Nat.div_mul_le_self _ _
    · refine (Nat.lt_floor_add_one a).trans_le ?_
      have a1 := Nat.div_add_mod ⌊a⌋₊ n
      have a2 := Nat.mod_lt ⌊a⌋₊ hn
      have : ⌊a⌋₊ + 1 ≤ (⌊a⌋₊ / n + 1) * n := by rw [add_mul, mul_comm (⌊a⌋₊ / n) n]; omega
      exact_mod_cast this
  · rw [Nat.floor_of_nonpos h.le, Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le n0.le), Nat.zero_div]
theorem floor_desc {a : ℝ} {j J : ℕ} (h : j ≤ J) : ⌊a * 2 ^ j⌋₊ = ⌊a * 2 ^ J⌋₊ / 2 ^ (J - j) := by
  have := fl_div (a * 2 ^ J) (n := 2 ^ (J - j)) (by positivity)
  rw [← this]; congr 1
  push_cast
  rw [eq_div_iff (by positivity), mul_assoc, ← pow_add]; congr 2; omega
theorem dy_sub {p q : Cu} (h : q.1 ≤ p.1) {x : V3_D} (hp : x ∈ dyCube p) (hq : x ∈ dyCube q) : dyCube p ⊆ dyCube q := fun y hy => mem_dy'.2 fun i => by
  refine ⟨(mem_dy'.1 hy i).1, ?_⟩
  rw [floor_desc h, (mem_dy'.1 hy i).2, ← (mem_dy'.1 hp i).2, ← floor_desc h, (mem_dy'.1 hq i).2]
theorem dy_lt1 {q : Cu} (h : vd q) {x : V3_D} (hx : x ∈ dyCube q) (i : Fin 3) : x i < 1 := by
  refine (mem_dy.1 hx i).2.trans_le ?_
  rw [div_le_one (two_pos' _)]; exact_mod_cast h i
theorem cuOf_lev {J : ℕ} {x : V3_D} (h : ∀ i, 0 ≤ x i ∧ x i < 1) : cuOf J x ∈ lev J := mem_lev.2 ⟨rfl, fun i => by
  unfold cuOf; rw [ix_mk]
  refine (Nat.floor_lt (mul_nonneg (h i).1 (two_pos' J).le)).2 ?_
  show _ < ((2 ^ J : ℕ) : ℝ); push_cast; have := two_pos' J; nlinarith [(h i).2]⟩
open Classical in
def desc (q : Cu) (J : ℕ) : Finset Cu := (lev J).filter fun p => dyCube p ⊆ dyCube q
theorem mem_desc {q p : Cu} {J : ℕ} : p ∈ desc q J ↔ (p.1 = J ∧ vd p) ∧ dyCube p ⊆ dyCube q := by
  classical
  unfold desc; rw [Finset.mem_filter, mem_lev]
theorem desc_cover {q : Cu} (h : vd q) {J : ℕ} (hJ : q.1 ≤ J) {x : V3_D} (hx : x ∈ dyCube q) : ∃ p ∈ desc q J, x ∈ dyCube p := by
  have h0 : ∀ i, 0 ≤ x i := fun i => (mem_dy'.1 hx i).1
  exact ⟨cuOf J x, mem_desc.2 ⟨mem_lev.1 (cuOf_lev fun i => ⟨h0 i, dy_lt1 h hx i⟩), dy_sub hJ (cuOf_mem h0) hx⟩, cuOf_mem h0⟩
theorem nb_desc {p q : Cu} (h : nb q) (hp : vd p) (hj : q.1 ≤ p.1) (hs : dyCube p ⊆ dyCube q) : nb p := by
  refine ⟨hp, fun i => ?_⟩
  have c := mem_dy'.1 (hs (corner_mem p)) i
  have e : ix q i = ix p i / 2 ^ (p.1 - q.1) := by
    rw [← c.2, floor_desc hj]; congr 1
    unfold corner; rw [div_mul_cancel₀ _ (two_pos' _).ne', Nat.floor_natCast]
  refine ⟨fun h0 => (h.2 i).1 (by rw [e, h0]; simp), fun h1 => (h.2 i).2 ?_⟩
  have e2 : 2 ^ p.1 = 2 ^ q.1 * 2 ^ (p.1 - q.1) := by rw [← pow_add]; congr 1; omega
  have p1 : 0 < 2 ^ (p.1 - q.1) := by positivity
  have p2 : 0 < 2 ^ q.1 := by positivity
  rw [e, h1, e2]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, one_mul]; omega
  · rw [Nat.sub_add_cancel p2]
    have : 0 < 2 ^ q.1 * 2 ^ (p.1 - q.1) := by positivity
    omega

/-! ## Cubes that meet a plane -/
open Classical in
def mt (J : ℕ) (ν : V3_D) (c : ℝ) : Finset Cu := (lev J).filter fun p => ∃ x ∈ dyCube p, dot3_D ν x = c
theorem mt_card {ν : V3_D} (h1 : ∀ i, |ν i| ≤ 1) (h2 : ∃ i, 1 / 2 ≤ |ν i|) (J : ℕ) (c : ℝ) : (mt J ν c).card ≤ 9 * 4 ^ J := by
  classical
  obtain ⟨i, hi⟩ := h2
  let f : Cu → (Fin 2 → ℕ) := fun p k => ix p (i.succAbove k)
  have A : ((mt J ν c).image f).card ≤ 4 ^ J := by
    have : (mt J ν c).image f ⊆ Fintype.piFinset fun _ : Fin 2 => Finset.range (2 ^ J) := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨e, v⟩ := mem_lev.1 (Finset.mem_filter.1 hp).1
      exact Fintype.mem_piFinset.2 fun k => Finset.mem_range.2 (by rw [← e]; exact v _)
    refine (Finset.card_le_card this).trans ?_
    rw [Fintype.card_piFinset]; simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine (Finset.card_le_mul_card_image (f := f) _ 9 fun a ha => ?_).trans (Nat.mul_le_mul_left _ A)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  have key : ∀ p' ∈ (mt J ν c).filter (fun x => f x = f p), ix p' i ∈ Finset.Icc (ix p i - 4) (ix p i + 4) := by
    intro p' hp'
    obtain ⟨hp', hf⟩ := Finset.mem_filter.1 hp'
    obtain ⟨l1, x, hx, ex⟩ := Finset.mem_filter.1 hp
    obtain ⟨l2, y, hy, ey⟩ := Finset.mem_filter.1 hp'
    have j1 := (mem_lev.1 l1).1
    have j2 := (mem_lev.1 l2).1
    have hx := mem_dy.1 hx; have hy := mem_dy.1 hy
    rw [j1] at hx; rw [j2] at hy
    set h := (2 : ℝ) ^ J with hh
    have h0 : 0 < h := two_pos' J
    have hx' : ∀ k, (ix p k : ℝ) ≤ x k * h ∧ x k * h < ix p k + 1 := fun k => ⟨(div_le_iff₀ h0).1 (hx k).1, (lt_div_iff₀ h0).1 (hx k).2⟩
    have hy' : ∀ k, (ix p' k : ℝ) ≤ y k * h ∧ y k * h < ix p' k + 1 := fun k => ⟨(div_le_iff₀ h0).1 (hy k).1, (lt_div_iff₀ h0).1 (hy k).2⟩
    have o : ∀ k : Fin 2, |ν (i.succAbove k) * (x (i.succAbove k) * h - y (i.succAbove k) * h)| ≤ 1 := fun k => by
      have e : (ix p' (i.succAbove k) : ℝ) = ix p (i.succAbove k) := by exact_mod_cast congrFun hf k
      have a := hx' (i.succAbove k); have b := hy' (i.succAbove k)
      rw [e] at b
      rw [abs_mul]
      exact mul_le_one₀ (h1 _) (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    unfold dot3_D at ex ey
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_two] at ex ey
    have s : ν i * (x i * h - y i * h) = -(ν (i.succAbove 0) * (x (i.succAbove 0) * h - y (i.succAbove 0) * h)) - ν (i.succAbove 1) * (x (i.succAbove 1) * h - y (i.succAbove 1) * h) := by
      linear_combination h * ex - h * ey
    have s' : |ν i| * |x i * h - y i * h| ≤ 2 := by
      rw [← abs_mul, s]
      have a := abs_le.1 (o 0); have b := abs_le.1 (o 1)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have s2 : |x i * h - y i * h| ≤ 4 := by nlinarith [abs_nonneg (x i * h - y i * h)]
    have a := hx' i; have b := hy' i; have d := abs_le.1 s2
    have q1 : (ix p i : ℝ) < ix p' i + 5 := by linarith
    have q2 : (ix p' i : ℝ) < ix p i + 5 := by linarith
    have q1 : ix p i < ix p' i + 5 := by exact_mod_cast q1
    have q2 : ix p' i < ix p i + 5 := by exact_mod_cast q2
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  refine (Finset.card_le_card_of_injOn (fun p' => ix p' i) key ?_).trans (by rw [Nat.card_Icc]; omega)
  intro a ha b hb e
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  refine cu_ext ((mem_lev.1 (Finset.mem_filter.1 a1).1).1.trans (mem_lev.1 (Finset.mem_filter.1 b1).1).1.symm) fun k => ?_
  refine Fin.succAboveCases i e (fun k => ?_) k
  exact congrFun (a2.trans b2.symm) k
theorem not_mt {J : ℕ} {ν : V3_D} {c : ℝ} {p : Cu} (hp : p.1 = J ∧ vd p) (h : p ∉ mt J ν c) {x : V3_D} (hx : x ∈ dyCube p) : dot3_D ν x ≠ c := by
  classical
  exact fun e =>
    h (Finset.mem_filter.2 ⟨mem_lev.2 hp, x, hx, e⟩)

/-! ## Costs -/
def cs (ρ : ℝ) (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹ ^ (2 + ρ)
def rr (ρ : ℝ) (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹ ^ ρ
theorem cs_nn (ρ : ℝ) (j : ℕ) : 0 ≤ cs ρ j := Real.rpow_nonneg (by positivity) _
theorem cs_eq (ρ : ℝ) (j : ℕ) : 4 ^ j * cs ρ j = rr ρ j := by
  unfold cs rr
  rw [Real.rpow_add (by positivity), Real.rpow_two, ← mul_assoc]
  have : (4 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹) ^ 2 = 1 := by rw [inv_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  rw [this, one_mul]
theorem rr_tend {ρ : ℝ} (h : 0 < ρ) : Tendsto (rr ρ) atTop (𝓝 0) := by
  have a : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have b := (Real.continuousAt_rpow_const 0 ρ (Or.inr h.le)).tendsto.comp a
  rw [Real.zero_rpow h.ne'] at b; exact b
theorem mt_cost {ν : V3_D} (h1 : ∀ i, |ν i| ≤ 1) (h2 : ∃ i, 1 / 2 ≤ |ν i|) (J : ℕ) (c ρ : ℝ) : ((mt J ν c).card : ℝ) * cs ρ J ≤ 9 * rr ρ J := by
  rw [← cs_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mt_card h1 h2 J c) (cs_nn _ _)

/-! ## Partial solutions -/
theorem WZ.zero : WZ fun _ => 0 := fun f _ => by simp
theorem WZ.add {U V : V3_D → V3_D} (h : WZ U) (h' : WZ V) : WZ fun x => U x + V x := fun f hf => by
  obtain ⟨a, b⟩ := h f hf
  obtain ⟨a', b'⟩ := h' f hf
  have e : (fun x => ∑ i, (U x + V x) i * fderiv ℝ f x (E3 i)) = fun x => (∑ i, U x i * fderiv ℝ f x (E3 i)) + ∑ i, V x i * fderiv ℝ f x (E3 i) := by
    funext x; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  rw [e]; exact ⟨a.add a', by rw [integral_add a a', b, b', add_zero]⟩
theorem WZ.sum {ι : Type*} (s : Finset ι) {U : ι → V3_D → V3_D} (h : ∀ i ∈ s, WZ (U i)) : WZ fun x => ∑ i ∈ s, U i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WZ.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
structure Is (W : Set V3_D) (K ρ : ℝ) (J : ℕ) (q : Cu) (u : V3_D → V3_D) (e : ℝ) (V : V3_D → V3_D) (P E : Finset Cu) : Prop where
  meas : Measurable V
  wz : WZ V
  bd : ∀ x i, |V x i| ≤ K
  supp : ∀ x ∉ dyCube q, V x = 0
  disj : Disjoint P E
  sub : ∀ p ∈ P ∪ E, p.1 ≤ J ∧ vd p ∧ dyCube p ⊆ dyCube q
  cov : ∀ x ∈ dyCube q, ∃ p ∈ P ∪ E, x ∈ dyCube p
  uni : ∀ p ∈ P ∪ E, ∀ p' ∈ P ∪ E, ∀ x, x ∈ dyCube p → x ∈ dyCube p' → p = p'
  pure : ∀ p ∈ P, nb p ∧ ∃ w ∈ W, ∀ x ∈ dyCube p, u x + V x = w
  cost : ∑ p ∈ E, cs ρ p.1 ≤ e
def Sol (W : Set V3_D) (K ρ : ℝ) (J : ℕ) (q : Cu) (u : V3_D → V3_D) (e : ℝ) : Prop := ∃ V P E, Is W K ρ J q u e V P E
variable {W : Set V3_D} {K ρ : ℝ} {J : ℕ} {q : Cu} {u : V3_D → V3_D} {e : ℝ}
theorem Sol.exc (hK : 0 ≤ K) (h : q.1 ≤ J) (hq : vd q) (he : cs ρ q.1 ≤ e) : Sol W K ρ J q u e :=
  ⟨fun _ => 0, ∅, {q}, measurable_const, WZ.zero, fun x i => by simpa using hK, fun _ _ => rfl, by simp, by simpa using ⟨h, hq⟩, fun x hx => ⟨q, by simp, hx⟩, by simp, by simp, by simpa using he⟩
theorem Sol.pu (hK : 0 ≤ K) (h : q.1 ≤ J) (hq : nb q) {w : V3_D} (hw : w ∈ W) (hu : ∀ x ∈ dyCube q, u x = w) (he : 0 ≤ e) : Sol W K ρ J q u e :=
  ⟨fun _ => 0, {q}, ∅, measurable_const, WZ.zero, fun x i => by simpa using hK, fun _ _ => rfl, by simp, by simpa using ⟨h, hq.1⟩, fun x hx => ⟨q, by simp, hx⟩, by simp,
    fun p hp => by rw [Finset.mem_singleton.1 hp]; exact ⟨hq, w, hw, fun x hx => by rw [hu x hx, add_zero]⟩, by simpa using he⟩
theorem Sol.mono {K' e' : ℝ} {J' : ℕ} (h : Sol W K ρ J q u e) (hK : K ≤ K') (hJ : J ≤ J') (he : e ≤ e') : Sol W K' ρ J' q u e' := by
  obtain ⟨V, P, E, h⟩ := h
  exact ⟨V, P, E, h.meas, h.wz, fun x i => (h.bd x i).trans hK, h.supp, h.disj, fun p hp => ⟨(h.sub p hp).1.trans hJ, (h.sub p hp).2⟩, h.cov, h.uni, h.pure, h.cost.trans he⟩
theorem Sol.congr {u' : V3_D → V3_D} (h : Sol W K ρ J q u e) (hu : ∀ x ∈ dyCube q, u' x = u x) : Sol W K ρ J q u' e := by
  obtain ⟨V, P, E, h⟩ := h
  refine ⟨V, P, E, h.meas, h.wz, h.bd, h.supp, h.disj, h.sub, h.cov, h.uni, fun p hp => ⟨(h.pure p hp).1, ?_⟩, h.cost⟩
  obtain ⟨w, hw, k⟩ := (h.pure p hp).2
  exact ⟨w, hw, fun x hx => by rw [hu x ((h.sub p (Finset.mem_union_left _ hp)).2.2 hx)]; exact k x hx⟩
/-- add a correction -/
theorem Sol.add {V₁ : V3_D → V3_D} {K₁ : ℝ} (m : Measurable V₁) (z : WZ V₁) (b : ∀ x i, |V₁ x i| ≤ K₁) (s : ∀ x ∉ dyCube q, V₁ x = 0) (h : Sol W K ρ J q (fun x => u x + V₁ x) e) :
    Sol W (K₁ + K) ρ J q u e := by
  obtain ⟨V, P, E, h⟩ := h
  refine ⟨fun x => V₁ x + V x, P, E, m.add h.meas, z.add h.wz, fun x i => (abs_add_le _ _).trans (add_le_add (b x i) (h.bd x i)), fun x hx => by rw [s x hx, h.supp x hx, add_zero], h.disj, h.sub, h.cov, h.uni,
    fun p hp => ⟨(h.pure p hp).1, ?_⟩, h.cost⟩
  obtain ⟨w, hw, k⟩ := (h.pure p hp).2
  exact ⟨w, hw, fun x hx => by rw [← add_assoc]; exact k x hx⟩
/-- put the solutions on the subcubes of one level together -/
theorem Sol.split (hK : 0 ≤ K) (hq : vd q) {j : ℕ} (hj : q.1 ≤ j) {f : Cu → ℝ} (h : ∀ p ∈ desc q j, Sol W K ρ J p u (f p)) : Sol W K ρ J q u (∑ p ∈ desc q j, f p) := by
  classical
  have h' : ∀ p, ∃ V P E, p ∈ desc q j → Is W K ρ J p u (f p) V P E := fun p => by
    by_cases hp : p ∈ desc q j
    · obtain ⟨V, P, E, a⟩ := h p hp; exact ⟨V, P, E, fun _ => a⟩
    · exact ⟨fun _ => 0, ∅, ∅, fun h => absurd h hp⟩
  choose V P E H using h'
  have un : ∀ a ∈ desc q j, ∀ b ∈ desc q j, ∀ x, x ∈ dyCube a → x ∈ dyCube b → a = b := fun a ha b hb x hx hy =>
    dy_uniq ((mem_desc.1 ha).1.1.trans (mem_desc.1 hb).1.1.symm) hx hy
  have val : ∀ a ∈ desc q j, ∀ x ∈ dyCube a, ∑ p ∈ desc q j, V p x = V a x := fun a ha x hx =>
    Finset.sum_eq_single_of_mem a ha fun b hb hne => (H b hb).supp x fun hx' => hne (un b hb a ha x hx' hx)
  have non : ∀ x, (∀ a ∈ desc q j, x ∉ dyCube a) → ∑ p ∈ desc q j, V p x = 0 := fun x hx => Finset.sum_eq_zero fun a ha => (H a ha).supp x (hx a ha)
  have mem : ∀ p, p ∈ (desc q j).biUnion P ∪ (desc q j).biUnion E → ∃ a ∈ desc q j, p ∈ P a ∪ E a := fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hp; exact ⟨a, ha, Finset.mem_union_left _ h⟩
    · obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hp; exact ⟨a, ha, Finset.mem_union_right _ h⟩
  have same : ∀ a ∈ desc q j, ∀ b ∈ desc q j, ∀ p, p ∈ P a ∪ E a → p ∈ P b ∪ E b → a = b := fun a ha b hb p hp hp' =>
    un a ha b hb _ (((H a ha).sub p hp).2.2 (corner_mem p)) (((H b hb).sub p hp').2.2 (corner_mem p))
  refine ⟨fun x => ∑ p ∈ desc q j, V p x, (desc q j).biUnion P, (desc q j).biUnion E, ?_, WZ.sum _ fun p hp => (H p hp).wz, fun x i => ?_, fun x hx => ?_, ?_, fun p hp => ?_, fun x hx => ?_, fun p hp p' hp' x hx hx' => ?_, fun p hp => ?_, ?_⟩
  · exact Finset.measurable_sum _ fun p hp => (H p hp).meas
  · by_cases hx : ∃ a ∈ desc q j, x ∈ dyCube a
    · obtain ⟨a, ha, hx⟩ := hx
      show |(∑ p ∈ desc q j, V p x) i| ≤ K
      rw [val a ha x hx]; exact (H a ha).bd x i
    · push_neg at hx
      show |(∑ p ∈ desc q j, V p x) i| ≤ K
      rw [non x hx]; simpa using hK
  · exact non x fun a ha h => hx ((mem_desc.1 ha).2 h)
  · refine Finset.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨a, ha, h1⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨b, hb, h2⟩ := Finset.mem_biUnion.1 hp'
    have := same a ha b hb p (Finset.mem_union_left _ h1) (Finset.mem_union_right _ h2)
    subst this
    exact Finset.disjoint_left.1 (H a ha).disj h1 h2
  · obtain ⟨a, ha, h1⟩ := mem p hp
    have := (H a ha).sub p h1
    exact ⟨this.1, this.2.1, this.2.2.trans (mem_desc.1 ha).2⟩
  · obtain ⟨a, ha, hx⟩ := desc_cover hq hj hx
    obtain ⟨p, hp, hx⟩ := (H a ha).cov x hx
    refine ⟨p, ?_, hx⟩
    rcases Finset.mem_union.1 hp with hp | hp
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, hp⟩)
  · obtain ⟨a, ha, h1⟩ := mem p hp
    obtain ⟨b, hb, h2⟩ := mem p' hp'
    have := un a ha b hb x (((H a ha).sub p h1).2.2 hx) (((H b hb).sub p' h2).2.2 hx')
    subst this
    exact (H a ha).uni p h1 p' h2 x hx hx'
  · obtain ⟨a, ha, h1⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨n, w, hw, k⟩ := (H a ha).pure p h1
    refine ⟨n, w, hw, fun x hx => ?_⟩
    show u x + ∑ p ∈ desc q j, V p x = w
    rw [val a ha x (((H a ha).sub p (Finset.mem_union_left _ h1)).2.2 hx)]; exact k x hx
  · rw [Finset.sum_biUnion]
    · exact Finset.sum_le_sum fun p hp => (H p hp).cost
    · intro a ha b hb hne
      refine Finset.disjoint_left.2 fun p hp hp' => hne (same a ha b hb p (Finset.mem_union_right _ hp) (Finset.mem_union_right _ hp'))
theorem sum_desc_le {f : Cu → ℝ} (hf : ∀ p, 0 ≤ f p) {S : Finset Cu} {j j' : ℕ} (hS : S ⊆ lev j) : ∑ a ∈ S, ∑ p ∈ desc a j', f p ≤ ∑ p ∈ lev j', f p := by
  classical
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by obtain ⟨a, -, h⟩ := Finset.mem_biUnion.1 hp; exact mem_lev.2 (mem_desc.1 h).1) fun p _ _ => hf p
  · intro a ha b hb hne
    refine Finset.disjoint_left.2 fun p hp hp' => hne ?_
    exact dy_uniq ((mem_lev.1 (hS ha)).1.trans (mem_lev.1 (hS hb)).1.symm) ((mem_desc.1 hp).2 (corner_mem p)) ((mem_desc.1 hp').2 (corner_mem p))
#print axioms Sol.split
#print axioms mt_card
end FH.K
