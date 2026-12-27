/-
FH.GR_15b: the grid shifts of the inner cube, and **Lemma G.15** itself from `ExpM` and `MeasG` (see GR_15). No axioms, no `sorry`.
-/
import FH.GR_15
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {M : Model} {F : Fix3} {q : Par}

/-- the inner cube with grid shifts `m₀ + s` -/
def shc (Q : Box) (e : ℝ) (l m0 : ℕ) (hl : 0 < l) (s : ℕ × ℕ) : Box where
  x1 := Q.x1 + b₀ * (m0 + s.1 : ℕ)
  x2 := Q.x2 + b₀ * (m0 + s.2 : ℕ)
  L1 := l
  L2 := l
  t0 := ⌈Q.t0 + e * Q.s / 2⌉ + 1 / 2
  len := l
  s := l
  ph := Q.ph
  hlen := by exact_mod_cast hl

theorem one_shift (N : ℕ) (p : ℕ → Prop) [DecidablePred p] (h : ∀ a b, p a → p b → a = b) : ((Finset.range N).filter p).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => h a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

/-- "A given move crosses the lateral boundary with probability at most `C/(eD)`": at most `2N` of the `N²` shifts -/
theorem few (Q : Box) (e : ℝ) (l m0 : ℕ) (hl : 0 < l) (N : ℕ) (t : ℝ) (ev : FreeEvent) :
    ((((Finset.range N ×ˢ Finset.range N).filter fun s => crs (shc Q e l m0 hl s) t ev = true).card : ℕ) : ℝ) ≤ 2 * N := by
  classical
  have two : ∀ (y z : ℤ), ((Finset.range N).filter fun a : ℕ => y + 1 = z + b₀ * (m0 + a : ℕ) ∨ y + 1 = z + b₀ * (m0 + a : ℕ) + l).card ≤ 2 := by
    intro y z
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    have a := one_shift N (fun a : ℕ => y + 1 = z + b₀ * (m0 + a : ℕ)) (fun a b h1 h2 => by simp only [b₀] at h1 h2; omega)
    have b := one_shift N (fun a : ℕ => y + 1 = z + b₀ * (m0 + a : ℕ) + l) (fun a b h1 h2 => by simp only [b₀] at h1 h2; omega)
    omega
  rcases ev with ⟨x, h, a, b, a', b'⟩ | ⟨x, a, a'⟩
  · rcases h with _ | _
    · have sb : ((Finset.range N ×ˢ Finset.range N).filter fun s => crs (shc Q e l m0 hl s) t (.move x false a b a' b') = true) ⊆
          Finset.range N ×ˢ ((Finset.range N).filter fun a : ℕ => x.2 + 1 = Q.x2 + b₀ * (m0 + a : ℕ) ∨ x.2 + 1 = Q.x2 + b₀ * (m0 + a : ℕ) + l) := by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
        obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
        refine Finset.mem_product.2 ⟨h3, Finset.mem_filter.2 ⟨h4, ?_⟩⟩
        simp only [crs, decide_eq_true_eq, Box.sites, shc, nbr, Finset.mem_product, Finset.mem_Ico, if_false, Bool.false_eq_true] at h2
        omega
      have := Finset.card_le_card sb
      rw [Finset.card_product, Finset.card_range] at this
      have := this.trans (Nat.mul_le_mul_left N (two x.2 Q.x2))
      calc _ ≤ ((N * 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    · have sb : ((Finset.range N ×ˢ Finset.range N).filter fun s => crs (shc Q e l m0 hl s) t (.move x true a b a' b') = true) ⊆
          ((Finset.range N).filter fun a : ℕ => x.1 + 1 = Q.x1 + b₀ * (m0 + a : ℕ) ∨ x.1 + 1 = Q.x1 + b₀ * (m0 + a : ℕ) + l) ×ˢ Finset.range N := by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
        obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨h3, ?_⟩, h4⟩
        simp only [crs, decide_eq_true_eq, Box.sites, shc, nbr, Finset.mem_product, Finset.mem_Ico, if_true] at h2
        omega
      have := Finset.card_le_card sb
      rw [Finset.card_product, Finset.card_range] at this
      have := this.trans (Nat.mul_le_mul_right N (two x.1 Q.x1))
      calc _ ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
  · simp [crs]

/-- side and distances of the shifted cubes -/
theorem shc_ok {Q : Box} (hQ : Q.IsCube) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 20) (big : 2048 ≤ e * Q.s) : ∃ (l m0 N : ℕ) (hl : 0 < l), 1 ≤ N ∧ e * Q.s / 1024 ≤ N ∧
    ∀ s ∈ Finset.range N ×ˢ Finset.range N, InnerOk Q (shc Q e l m0 hl s) e := by
  have D0 : 0 < Q.s := by by_contra h; nlinarith
  set D := Q.s with hD
  have b : (b₀ : ℝ) = 256 := by norm_num [b₀]
  have x0 : 0 ≤ (1 - 2 * e) * D / 256 := by have : 0 ≤ 1 - 2 * e := by linarith
                                            positivity
  have f1 := Nat.floor_le x0
  have f2 := Nat.lt_floor_add_one ((1 - 2 * e) * D / 256)
  have g1 := Nat.le_ceil (e * D / 2 / 256)
  have g2 := Nat.ceil_lt_add_one (show 0 ≤ e * D / 2 / 256 by positivity)
  have h1 := Nat.floor_le (show 0 ≤ e * D / 512 by positivity)
  have h2 := Nat.lt_floor_add_one (e * D / 512)
  set k := ⌊(1 - 2 * e) * D / 256⌋₊
  set m0 := ⌈e * D / 2 / 256⌉₊
  set N := ⌊e * D / 512⌋₊
  have kp : (0 : ℝ) < k := by nlinarith
  have kp' : 0 < k := by exact_mod_cast kp
  have N1 : 1 ≤ N := by have : (0 : ℝ) < N := by linarith
                        exact_mod_cast this
  refine ⟨b₀ * k, m0, N, by simp only [b₀]; omega, N1, by linarith, fun s hs => ?_⟩
  obtain ⟨s1, s2⟩ := Finset.mem_product.1 hs
  rw [Finset.mem_range] at s1 s2
  have s1' : (s.1 : ℝ) + 1 ≤ N := by exact_mod_cast s1
  have s2' : (s.2 : ℝ) + 1 ≤ N := by exact_mod_cast s2
  obtain ⟨⟨p1, p2, p3, p4⟩, q1, q2, q3⟩ := hQ
  rw [b] at q2
  obtain ⟨q4, q5⟩ := abs_le.1 q2
  have q1' : (Q.L2 : ℝ) = Q.L1 := by rw [q1]
  have c1 := Int.le_ceil (Q.t0 + e * D / 2)
  have c2 := Int.ceil_lt_add_one (Q.t0 + e * D / 2)
  have t1 : Q.t1 = Q.t0 + D := by unfold Box.t1; rw [q3]
  have lr : ((b₀ * k : ℕ) : ℝ) = 256 * k := by push_cast; rw [b]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩, rfl, ?_, ?_, ⟨_, rfl⟩, ⟨⌈Q.t0 + e * D / 2⌉ + (b₀ * k : ℕ), ?_⟩, ?_, ?_, ?_, ?_⟩
  · show (b₀ : ℤ) ∣ Q.x1 + b₀ * (m0 + s.1 : ℕ) - Q.ph.o.1
    have := dvd_add p1 (Dvd.intro ((m0 + s.1 : ℕ) : ℤ) rfl : (b₀ : ℤ) ∣ b₀ * (m0 + s.1 : ℕ))
    convert this using 1; ring
  · show (b₀ : ℤ) ∣ Q.x2 + b₀ * (m0 + s.2 : ℕ) - Q.ph.o.2
    have := dvd_add p2 (Dvd.intro ((m0 + s.2 : ℕ) : ℤ) rfl : (b₀ : ℤ) ∣ b₀ * (m0 + s.2 : ℕ))
    convert this using 1; ring
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · simp only [shc, sub_self, abs_zero]; positivity
  · show _ ≤ ((b₀ * k : ℕ) : ℝ); rw [lr]; linarith
  · show ((b₀ * k : ℕ) : ℝ) ≤ _; rw [lr]; linarith
  · simp only [Box.t1, shc]; push_cast; ring
  · intro x hx f
    simp only [Box.sites, shc, Finset.mem_product, Finset.mem_Ico] at hx
    obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hx
    have x1 : (Q.x1 : ℝ) + 256 * (m0 + s.1) ≤ x.1 := by rw [← b]; exact_mod_cast x1
    have x3 : (Q.x2 : ℝ) + 256 * (m0 + s.2) ≤ x.2 := by rw [← b]; exact_mod_cast x3
    have x2 : (x.1 : ℝ) + 1 ≤ (Q.x1 : ℝ) + 256 * (m0 + s.1) + 256 * k := by rw [← b]; exact_mod_cast x2
    have x4 : (x.2 : ℝ) + 1 ≤ (Q.x2 : ℝ) + 256 * (m0 + s.2) + 256 * k := by rw [← b]; exact_mod_cast x4
    have T0 : (shc Q e (b₀ * k) m0 (by simp only [b₀]; omega) s).t0 = ⌈Q.t0 + e * D / 2⌉ + 1 / 2 := rfl
    have T1 : (shc Q e (b₀ * k) m0 (by simp only [b₀]; omega) s).t1 = ⌈Q.t0 + e * D / 2⌉ + 1 / 2 + 256 * k := by rw [← lr]; rfl
    rw [T0, T1]
    cases f <;> simp only [faceDepth, t1] <;> constructor <;> linarith
  · intro x hx
    simp only [Box.sites, shc, Finset.mem_product, Finset.mem_Ico] at hx ⊢
    obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hx
    have x2' : (Q.x1 : ℝ) + 256 * (m0 + s.1) + 256 * k ≤ Q.x1 + Q.L1 := by linarith
    have x4' : (Q.x2 : ℝ) + 256 * (m0 + s.2) + 256 * k ≤ Q.x2 + Q.L2 := by linarith
    have x2'' : (Q.x1 : ℤ) + 256 * (m0 + s.1) + 256 * k ≤ Q.x1 + Q.L1 := by exact_mod_cast x2'
    have x4'' : (Q.x2 : ℤ) + 256 * (m0 + s.2) + 256 * k ≤ Q.x2 + Q.L2 := by exact_mod_cast x4'
    simp only [b₀] at x1 x2 x3 x4; push_cast at x1 x2 x3 x4
    omega
  · show (b₀ : ℤ) ∣ Q.x1 + b₀ * (m0 + s.1 : ℕ) - Q.x1; exact ⟨(m0 + s.1 : ℕ), by ring⟩
  · show (b₀ : ℤ) ∣ Q.x2 + b₀ * (m0 + s.2 : ℕ) - Q.x2; exact ⟨(m0 + s.2 : ℕ), by ring⟩

theorem Ws_nn {α : Type*} {f g : ℝ → ℝ} {t : α → ℝ} (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (c : α → Bool) : ∀ l : List α, 0 ≤ Ws f g t c l := by
  intro l
  induction l with
  | nil => simp [Ws]
  | cons a l ih =>
    have n0 : 0 ≤ nx f (t a) (l.map t) := by cases l <;> simp [nx, f0]
    have := g0 (t a)
    simp only [Ws]; split_ifs <;> linarith

theorem Xo_nn {fl : FreeList} (hs : StrictMono fl.2.1) (qq : ℝ) : 0 ≤ Xo qq fl := by
  unfold Xo Gs
  rw [gaps_sorted (List.pairwise_map.2 (((List.pairwise_lt_finRange fl.1).filter _).imp fun h => hs h)), ← gaps_sorted (List.pairwise_map.2 (((List.pairwise_lt_finRange fl.1).filter _).imp fun h => hs h))]
  have g1 : 0 ≤ ((gaps (((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)).map fl.2.1)).map fun g => logp (qq / g)).sum := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact logp_nn _)
  have g2 : 0 ≤ ((((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)).map fl.2.1).map fun x => logp (qq / dh x)).sum := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact logp_nn _)
  positivity

set_option maxHeartbeats 2000000 in
/-- **Lemma G.15** -/
theorem G15_of (hx : ExpM M) (hm : MeasG M) : G_15 M := by
  classical
  obtain ⟨Cq, hCq, c0, hc0, C, hC, hx⟩ := hx
  refine ⟨Cq, hCq, fun F hF hτ => ?_⟩
  obtain ⟨t, hx⟩ := hx F hF hτ
  refine ⟨t, fun e e0 e1 Ca => ?_⟩
  set A1 := (C + |Ca| + 1) / c0 with hA1
  have A10 : 0 < A1 := by positivity
  refine ⟨4096 * A1 / e, by positivity, 2048 / e, fun q hq μ m Q lam ext b z0 hD hQ hw hb z00 z01 hi hP low => ?_⟩
  have big : 2048 ≤ e * Q.s := by rw [div_le_iff₀ e0] at hD; linarith
  have D1 : 1 ≤ Q.s := by by_contra h; nlinarith
  obtain ⟨l, m0, N, hl, N1, Nl, inn⟩ := shc_ok hQ e0 e1 big
  have ex := hx q hq μ m Q lam ext b z0 D1 hQ hw hb z00 z01 hi hP
  set D := Q.s with hDd
  set qq := D ^ (-2 : ℝ) / Cq with hqq
  have me := hm F q μ m D z0 b ext Q lam hP
  have D3 : 1 ≤ D ^ 3 := one_le_pow₀ D1
  have Dp : 0 < D := by linarith
  -- abbreviation
  set I := fun f : FreeList → ℝ≥0∞ => Zu M F q μ m D z0 b ext Q lam f with hI
  have mono : ∀ {f g : FreeList → ℝ≥0∞}, (∀ fl : FreeList, StrictMono fl.2.1 → f fl ≤ g fl) → I f ≤ I g := fun h => Zu_mono h
  set A0 := (C + |Ca|) * D ^ 3 / c0 with hA0
  have A00 : 0 ≤ A0 := by positivity
  have Afin : I (fun _ => 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mono fun fl hs => ?_).trans ex)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc0.le (Xo_nn hs _)))
  -- the mean, from the exponential moment
  have mean : I (fun fl => er (Xo qq fl)) ≤ er (A0 + 1 / c0) * I fun _ => 1 := by
    have h1 : I (fun fl => er (Xo qq fl)) ≤ I fun fl => er A0 * 1 + er (Real.exp (-(c0 * A0)) / c0) * er (Real.exp (c0 * Xo qq fl)) := by
      refine mono fun fl hs => ?_
      rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add A00 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (c0 * (Xo qq fl - A0))
      have e2 : Real.exp (-(c0 * A0)) / c0 * Real.exp (c0 * Xo qq fl) = Real.exp (c0 * (Xo qq fl - A0)) / c0 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      rw [e2, ← sub_le_iff_le_add', le_div_iff₀ hc0]; linarith
    have h2 : (I fun fl => er A0 * 1 + er (Real.exp (-(c0 * A0)) / c0) * er (Real.exp (c0 * Xo qq fl))) =
        er A0 * I (fun _ => 1) + er (Real.exp (-(c0 * A0)) / c0) * I fun fl => er (Real.exp (c0 * Xo qq fl)) := by
      rw [hI]; dsimp only
      rw [Zu_add fun n ev => ((me n ev).1.mul_const _), Zu_smul ENNReal.ofReal_ne_top, Zu_smul ENNReal.ofReal_ne_top]
    refine h1.trans (h2.le.trans ?_)
    have ea : er (A0 + 1 / c0) = er A0 + er (1 / c0) := ENNReal.ofReal_add A00 (by positivity)
    rw [ea, add_mul]
    refine add_le_add_left ?_ _
    calc er (Real.exp (-(c0 * A0)) / c0) * I (fun fl => er (Real.exp (c0 * Xo qq fl))) ≤ er (Real.exp (-(c0 * A0)) / c0) * er (Real.exp (C * D ^ 3)) := mul_le_mul_left' ex _
      _ = er (1 / c0 * Real.exp (-(|Ca| * D ^ 3))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [div_mul_eq_mul_div, ← Real.exp_add, one_div, inv_mul_eq_div]; congr 2
        rw [hA0]; field_simp; ring
      _ ≤ er (1 / c0) * er (Real.exp (-(Ca * D ^ 3))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))) (by positivity))
      _ ≤ _ := mul_le_mul_left' low _
  set A := A0 + 1 / c0 with hA
  have Ap : 0 < A := by positivity
  have AA : A ≤ A1 * D ^ 3 := by
    rw [hA, hA0, hA1]
    have : 1 / c0 ≤ 1 / c0 * D ^ 3 := le_mul_of_one_le_right (by positivity) D3
    calc _ ≤ (C + |Ca|) * D ^ 3 / c0 + 1 / c0 * D ^ 3 := by linarith
      _ = _ := by ring
  have Np : (0 : ℝ) < N := by exact_mod_cast N1
  -- averaging over the shifts
  set S := Finset.range N ×ˢ Finset.range N with hS
  set Fs : ℕ × ℕ → FreeList → ℝ := fun s fl => Ws (fun g => logp (qq / g)) (fun x => logp (qq / dh x)) fl.2.1 (fun i => crs (shc Q e l m0 hl s) (fl.2.1 i) (fl.2.2 i))
    ((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)) with hFs
  have Fs0 : ∀ s fl, 0 ≤ Fs s fl := fun s fl => Ws_nn (fun _ => logp_nn _) (fun _ => logp_nn _) _ _
  have avg : ∑ s ∈ S, I (fun fl => er (Fs s fl)) ≤ er (2 * N * A) * I fun _ => 1 := by
    refine (Zu_sum S _).trans ?_
    have h1 : I (fun fl => ∑ s ∈ S, er (Fs s fl)) ≤ I fun fl => er (2 * N) * er (Xo qq fl) := by
      refine mono fun fl hs => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => Fs0 s fl, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Xo_eq hs]
      exact Ws_sum (fun _ => logp_nn _) (fun _ => logp_nn _) S _ _ fun i _ => few Q e l m0 hl N _ _
    refine h1.trans ?_
    rw [hI]; dsimp only
    have em : er (2 * N * A) = er (2 * N) * er A := ENNReal.ofReal_mul (by positivity)
    rw [Zu_smul ENNReal.ofReal_ne_top, em, mul_assoc]
    exact mul_le_mul_left' mean _
  obtain ⟨s, hs, hF1⟩ : ∃ s ∈ S, I (fun fl => er (Fs s fl)) ≤ er (2 * A / N) * I fun _ => 1 := by
    by_contra hcon
    push_neg at hcon
    have ne : S.Nonempty := ⟨(0, 0), by rw [hS]; simp; omega⟩
    refine absurd (ENNReal.sum_lt_sum_of_nonempty ne hcon) (not_lt.2 (avg.trans (le_of_eq ?_)))
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    have : ((S.card : ℕ) : ℝ≥0∞) = er ((N : ℝ) * N) := by
      rw [hS, Finset.card_product, Finset.card_range, ← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
    rw [this, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  refine ⟨_, inn s hs, ?_⟩
  -- Markov
  set E : FreeList → Prop := EvE (shc Q e l m0 hl s) D Cq (4096 * A1 / e) with hE
  have tl : 4 * A / N ≤ 4096 * A1 / e * D ^ 2 := by
    rw [div_le_iff₀ Np]
    calc 4 * A ≤ 4 * (A1 * D ^ 3) := by linarith
      _ = 4096 * A1 / e * D ^ 2 * (e * D / 1024) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Nl (by positivity)
  have bad : I (fun fl => if E fl then 0 else 1) ≤ er (1 / 2) * I fun _ => 1 := by
    have h1 : I (fun fl => if E fl then 0 else 1) ≤ I fun fl => er (N / (4 * A)) * er (Fs s fl) := by
      refine mono fun fl hs' => ?_
      split_ifs with h
      · exact zero_le _
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 4096 * A1 / e * D ^ 2 < Fs s fl := by
          by_contra h'; exact h (EvE_of hCq Dp hs' qq hqq (not_lt.1 h'))
        have := tl.trans this.le
        rw [div_le_iff₀ Np] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    refine h1.trans ?_
    rw [hI]; dsimp only
    rw [Zu_smul ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left' hF1 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp; ring
  have split : I (fun _ => 1) = I (fun fl => if E fl then 1 else 0) + I fun fl => if E fl then 0 else 1 := by
    rw [hI]; dsimp only
    rw [← Zu_add fun n ev => ?_]
    · congr 1; funext fl; split_ifs <;> simp
    · exact (me n ev).1.mul (Measurable.ite ((me n ev).2 _ _ _ _) measurable_const measurable_const)
  show I (fun _ => 1) ≤ 2 * I fun fl => if E fl then 1 else 0
  have k := split.le.trans (add_le_add_left bad _)
  have hh : er (1 / 2) * I (fun _ => 1) = I (fun _ => 1) / 2 := by
    have e2 : er (1 / 2) = 2⁻¹ := by
      show ENNReal.ofReal (1 / 2) = 2⁻¹
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [e2, ENNReal.div_eq_inv_mul]
  rw [hh] at k
  have k2 : I (fun _ => 1) / 2 ≤ I fun fl => if E fl then 1 else 0 := by
    have := tsub_le_iff_right.2 k
    rwa [ENNReal.sub_half Afin] at this
  calc I (fun _ => 1) = 2 * (I (fun _ => 1) / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := mul_le_mul_left' k2 _

end FHGR
#print axioms FHGR.few
#print axioms FHGR.shc_ok
#print axioms FHGR.G15_of
