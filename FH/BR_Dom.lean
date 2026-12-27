/-
FH.BR_Dom: Lemma B.8 (l. 735) PROVED for the actual kernels of B_Defs, with the corrected class `PotOkR` (no empty support); 
`B_8R`: (B15), both forms, any wall, any exterior (open or conditional), any graph with loose edges. The pin rate is `√2·g·τ` per unit of
rescaled time (`amplitude`), so the free pins of the Poisson process have rate `√2·τ`.
-/
import FH.BR_Empty
import FH.Sanity
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

theorem n3_nonneg (b : Fin 3 → ℝ) : 0 ≤ n3 b := Real.sqrt_nonneg _
theorem abs_le_n3 (b : Fin 3 → ℝ) (i : Fin 3) : |b i| ≤ n3 b := by
  unfold n3
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => b i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-! ### the potential on a box -/

/-- unit cells that meet the box -/
def cellsOf (Q : Box) : Finset Cell := Q.sites ×ˢ Finset.Icc ⌊Q.t0⌋ ⌊Q.t1⌋

theorem meets_cell {Q : Box} {X : Finset Cell} (h : Q.meets X) : ∃ z ∈ cellsOf Q, z ∈ X := by
  obtain ⟨z, hz, hs, t, ⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨z, Finset.mem_product.2 ⟨hs, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, hz⟩
  · have : ⌊Q.t0⌋ < z.2 + 1 := by rw [Int.floor_lt]; push_cast; linarith
    omega
  · rw [Int.le_floor]; linarith

theorem inside_cell {Q : Box} {X : Finset Cell} (h : Q.inside X) (hX : X ≠ ∅) : ∃ z ∈ cellsOf Q, z ∈ X := by
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hX
  obtain ⟨hs, ht⟩ := h z hz
  have a : (z.2 : ℝ) ∈ cellTime z.2 := ⟨le_rfl, by linarith⟩
  have := ht a
  refine ⟨z, Finset.mem_product.2 ⟨hs, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, hz⟩
  · exact Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans this.1)
  · rw [Int.le_floor]; exact this.2

theorem cells_card {Q : Box} (hl : 1 ≤ Q.len) : ((cellsOf Q).card : ℝ) ≤ 3 * Q.vol := by
  unfold cellsOf Box.vol
  rw [Finset.card_product, Int.card_Icc]
  have h1 : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  have h2 : ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℝ) ≤ 3 * Q.len := by
    have a := Int.lt_floor_add_one Q.t0
    have b := Int.floor_le Q.t1
    have c : (((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℤ) : ℝ) = ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg]
      have : ⌊Q.t0⌋ ≤ ⌊Q.t1⌋ := Int.floor_le_floor (by unfold Box.t1; linarith [Q.hlen])
      omega
    have d : ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℝ) = (⌊Q.t1⌋ : ℝ) + 1 - ⌊Q.t0⌋ := by
      rw [← Int.cast_natCast, c]; push_cast; ring
    rw [d]; unfold Box.t1 at b; unfold Box.t1; linarith
  push_cast
  rw [h1]
  calc (Q.L1 : ℝ) * Q.L2 * _ ≤ (Q.L1 : ℝ) * Q.L2 * (3 * Q.len) := by gcongr
    _ = _ := by ring

/-- a sum of terms, each with a cell in the finite set `T`, is at most `ε₀|T|` -/
theorem pot_sum {ε₀ : ℝ} {Φ : MPot} (hΦ : PotOkB ε₀ Φ) (T : Finset Cell) (p : Finset Cell → Prop) (hp : ∀ X, p X → ∃ z ∈ T, z ∈ X)
    (h : History) (m : Marks) : |∑' X, if p X then Φ X h m else 0| ≤ ε₀ * T.card := by
  obtain ⟨β, h1, h2⟩ := hΦ.norm
  have β0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (h1 X h m)
  have fin : ∀ S : Finset (Finset Cell), ∑ X ∈ S, |if p X then Φ X h m else 0| ≤ ε₀ * T.card := by
    intro S
    calc ∑ X ∈ S, |if p X then Φ X h m else 0| ≤ ∑ X ∈ S, ∑ z ∈ T, if z ∈ X then β X else 0 := by
          refine Finset.sum_le_sum fun X _ => ?_
          split
          · next hX =>
            obtain ⟨z, hz, hzX⟩ := hp X hX
            refine (h1 X h m).trans ?_
            have := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by dsimp only; split; exacts [β0 X, le_rfl]) hz
            simpa [hzX] using this
          · rw [abs_zero]; exact Finset.sum_nonneg fun z _ => by split <;> simp [β0]
      _ = ∑ z ∈ T, ∑ X ∈ S.filter (fun X => z ∈ X), β X := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z ∈ T, ε₀ := by
          refine Finset.sum_le_sum fun z _ => le_trans (Finset.sum_le_sum fun X _ => ?_) (h2 z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.1 hX).2)
          have : (1 : ℝ) ≤ (1 + (cdiam X : ℝ)) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (cdiam X)])
          nlinarith [β0 X]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have sm : Summable fun X => |if p X then Φ X h m else 0| := summable_of_sum_le (fun _ => abs_nonneg _) fin
  calc _ ≤ ∑' X, |if p X then Φ X h m else 0| := by
        have := norm_tsum_le_tsum_norm (f := fun X => if p X then Φ X h m else 0) (by simpa [Real.norm_eq_abs] using sm)
        simpa [Real.norm_eq_abs] using this
    _ ≤ _ := Summable.tsum_le_of_sum_le sm fin

/-- `|Φ_Q| ≤ 3ε₀|Q|` for a side `≥ 1`, in both conventions of B.D4 -/
theorem Phi_bound {ε₀ : ℝ} {Φ : MPot} (hΦ : PotOkR ε₀ Φ) {Q : Box} (hl : 1 ≤ Q.len) (h0 : 0 ≤ ε₀) (ext : ExtB) (m : Marks) (h : History) :
    |B.PhiOn Φ Q ext m h| ≤ ε₀ * (3 * Q.vol) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cells_card hl) h0)
  cases ext with
  | open_ =>
    unfold B.PhiOn
    have e : (fun X => if Q.inside X then Φ X h m else 0) = fun X => if (Q.inside X ∧ X ≠ ∅) then Φ X h m else 0 := by
      funext X
      by_cases hX : X = ∅
      · subst hX; simp [hΦ.empty]
      · simp [hX]
    simp only [e]
    convert pot_sum hΦ.toPotOkB _ (fun X => Q.inside X ∧ X ≠ ∅) (fun X hX => inside_cell hX.1 hX.2) h m
  | cond h₀ m₀ => exact pot_sum hΦ.toPotOkB _ _ (fun X hX => meets_cell hX) _ _

/-! ### the free events of a box -/

instance : Fintype Letter := ⟨{.e, .d, .c, .s}, fun x => by cases x <;> simp⟩
def evs (R : Finset Site) : Finset FreeEvent :=
  (R ×ˢ (Finset.univ : Finset (Bool × Letter × Letter × Letter × Letter))).image (fun q => .move q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) ∪
  (R ×ˢ (Finset.univ : Finset (Letter × Letter))).image fun q => .pin q.1 q.2.1 q.2.2
theorem ok_mem {R : Finset Site} {ev : FreeEvent} (h : ev.ok R) : ev ∈ evs R := by
  unfold evs
  cases ev with
  | move x hor a b a' b' =>
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, hor, a, b, a', b'), Finset.mem_product.2 ⟨h.1, Finset.mem_univ _⟩, rfl⟩)
  | pin x a a' => exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, a, a'), Finset.mem_product.2 ⟨h.1, Finset.mem_univ _⟩, rfl⟩)
theorem evs_card (R : Finset Site) : (evs R).card ≤ 528 * R.card := by
  refine (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  have a : (Finset.univ : Finset (Bool × Letter × Letter × Letter × Letter)).card = 512 := by
    rw [Finset.card_univ]; simp only [Fintype.card_prod, Fintype.card_bool]; rw [show Fintype.card Letter = 4 from rfl]
  have b : (Finset.univ : Finset (Letter × Letter)).card = 16 := by
    rw [Finset.card_univ, Fintype.card_prod]; rfl
  rw [a, b]; omega

theorem exp_one_le : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
  have h2 : Real.exp 1 * Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 := Real.exp_pos 1
  nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]
theorem rate_nonneg (P : Params) (b : Fin 3 → ℝ) (ev : FreeEvent) : 0 ≤ rate P b ev := by
  cases ev <;> simp only [rate] <;> have := P.hτ <;> positivity
theorem okRate_nonneg (P : Params) (b : Fin 3 → ℝ) (Q : Box) (ev : FreeEvent) : 0 ≤ okRate P b Q ev := by
  unfold okRate; split
  · exact rate_nonneg P b ev
  · exact le_rfl
theorem rate_le (P : Params) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) (ev : FreeEvent) : rate P b ev ≤ 2 * P.τ := by
  have := P.hτ
  cases ev with
  | move =>
    have h : Real.exp (n3 b) ≤ 4 := (Real.exp_le_exp.2 hb).trans exp_one_le
    simp only [rate]; nlinarith
  | pin =>
    have h : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    simp only [rate]; nlinarith
/-- total rate at most `1056·τ` per site -/
theorem totRate_le (P : Params) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) (Q : Box) : totRate P b Q ≤ 1056 * P.τ * (Q.L1 * Q.L2) := by
  unfold totRate
  rw [tsum_eq_sum (s := evs Q.sites) fun ev h => by unfold okRate; rw [if_neg fun h' => h (ok_mem h')]]
  have h1 : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  have t := P.hτ
  calc _ ≤ ∑ _ev ∈ evs Q.sites, 2 * P.τ := Finset.sum_le_sum fun ev _ => by
        unfold okRate; split
        · exact rate_le P hb ev
        · positivity
    _ = (evs Q.sites).card * (2 * P.τ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (528 * Q.sites.card : ℕ) * (2 * P.τ) := by gcongr; exact evs_card _
    _ = _ := by push_cast; rw [h1]; ring

/-! ### one history -/

theorem occ_bounds (Q : Box) (w : Word) (l : List Timed) : |occupation Q w l| ≤ 2 * Q.vol := by
  unfold occupation
  have h1 : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Q.t0) (b := Q.t1) (C := 2 * (Q.L1 * Q.L2))
    (f := fun t => (count Q.sites (wordAt w l t) : ℝ)) fun t _ => by
      have h := count_bounds Q.sites (wordAt w l t)
      rw [Real.norm_eq_abs, abs_le, ← h1]
      have a : (0 : ℝ) ≤ count Q.sites (wordAt w l t) := by exact_mod_cast h.1
      have b : (count Q.sites (wordAt w l t) : ℝ) ≤ 2 * Q.sites.card := by exact_mod_cast h.2
      constructor <;> linarith
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  have : |Q.t1 - Q.t0| = Q.len := by unfold Box.t1; rw [add_sub_cancel_left, abs_of_pos Q.hlen]
  rw [this]; unfold Box.vol; ring

/-- exponent that a move takes from the horizontal field -/
def mvE (b : Fin 3 → ℝ) : FreeEvent → ℝ
  | .move _ h a _ a' _ => (if h then b 0 else b 1) * ((a.n - a'.n : ℤ) : ℝ) | .pin .. => 0

theorem amp_rate {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {R : Finset Site} {ev : FreeEvent} (h : ev.ok R) :
    amplitude P g ev * Real.exp (mvE b ev) ≤ g ^ (if ev.isPin then 1 else 0) * rate P b ev := by
  have t := P.hτ
  cases ev with
  | pin x a a' => simp only [amplitude, mvE, rate, FreeEvent.isPin, if_true, pow_one, Real.exp_zero, mul_one]; apply le_of_eq; ring
  | move x hor a b' a' b'' =>
    have h3 := (ordMove_conserves _ _ _ _ h.2.2).2.2
    have h4 : mvE b (.move x hor a b' a' b'') ≤ n3 b := by
      simp only [mvE]
      have h5 : |((a.n - a'.n : ℤ) : ℝ)| = 1 := by
        rcases h3 with h3 | h3
        · rw [show a.n - a'.n = -1 by omega]; norm_num
        · rw [show a.n - a'.n = 1 by omega]; norm_num
      refine (le_abs_self _).trans ?_
      rw [abs_mul, h5, mul_one]; split <;> exact abs_le_n3 b _
    simp only [amplitude, rate, FreeEvent.isPin]
    have := Real.exp_le_exp.2 h4
    simp only [Bool.false_eq_true, if_false, pow_zero, one_mul]
    nlinarith

/-- the exponent per volume -/
def cV (P : Params) (Cμ : ℝ) : ℝ := 2 * P.τ * |Cμ| + 7

theorem weight_le {P : Params} {Cμ : ℝ} (hS : Stand Cμ P) {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {Φ : MPot}
    (hΦ : PotOkR P.ε₀ Φ) {Q : Box} (hl : 1 ≤ Q.len) (ext : ExtB) (m : Marks) (w w' : Word) (pres : List Timed) {n : ℕ}
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b (B.PhiOn Φ Q ext m) Q w w' pres ts ev ≤ er (g ^ nPin ev) * er (∏ i, okRate P b Q (ev i)) * er (Real.exp (cV P Cμ * Q.vol)) := by
  by_cases hw : weight P g b (B.PhiOn Φ Q ext m) Q w w' pres ts ev = 0
  · rw [hw]; exact zero_le _
  have hok := (weight_ne hw).1
  obtain ⟨e0, e1, hμ, n0, n2⟩ := hS
  have t := P.hτ
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  unfold weight
  simp only
  split
  swap
  · exact zero_le _
  set l := allActs pres ts ev
  set occ := occupation Q w l
  have ho := abs_le.1 (occ_bounds Q w l)
  have hφ := (abs_le.1 (Phi_bound hΦ hl e0 ext m ⟨w, l⟩)).2
  have key : P.τ * P.μ * occ + ∑ i, b i * current P Q ev occ i + B.PhiOn Φ Q ext m ⟨w, l⟩ ≤ ∑ i, mvE b (ev i) + cV P Cμ * Q.vol := by
    have a1 : P.τ * P.μ * occ ≤ 2 * P.τ * |Cμ| * Q.vol := by
      have h1 : |P.μ * occ| ≤ |Cμ| * (2 * Q.vol) := by
        rw [abs_mul]
        have : |P.μ| ≤ |Cμ| := hμ.trans (by nlinarith [le_abs_self Cμ, abs_nonneg Cμ])
        exact mul_le_mul this (occ_bounds Q w l) (abs_nonneg _) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) t.le
      nlinarith
    have a2 : ∑ i, b i * current P Q ev occ i = ∑ i, mvE b (ev i) + b 2 * (occ - P.ν * Q.vol) := by
      simp only [Fin.sum_univ_three, current, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases ev i with
      | pin => simp [mvE]
      | move x h => cases h <;> simp [mvE]
    have a3 : b 2 * (occ - P.ν * Q.vol) ≤ 4 * Q.vol := by
      have h1 : |occ - P.ν * Q.vol| ≤ 4 * Q.vol := by rw [abs_le]; constructor <;> nlinarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ 1 * |occ - P.ν * Q.vol| := mul_le_mul_of_nonneg_right ((abs_le_n3 b 2).trans hb) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    have a4 : P.ε₀ * (3 * Q.vol) ≤ 3 * Q.vol := by nlinarith
    unfold cV; rw [a2]; nlinarith
  rw [er, er, er, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => okRate_nonneg _ _ _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have amp0 : ∀ i, 0 ≤ amplitude P g (ev i) := fun i => by cases ev i <;> simp only [amplitude] <;> positivity
  calc _ ≤ (∏ i, amplitude P g (ev i)) * Real.exp (∑ i, mvE b (ev i) + cV P Cμ * Q.vol) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (Finset.prod_nonneg fun i _ => amp0 i)
    _ = (∏ i, amplitude P g (ev i) * Real.exp (mvE b (ev i))) * Real.exp (cV P Cμ * Q.vol) := by
        rw [Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]; ring
    _ ≤ (∏ i, g ^ (if (ev i).isPin then 1 else 0) * rate P b (ev i)) * Real.exp (cV P Cμ * Q.vol) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => mul_nonneg (amp0 i) (Real.exp_pos _).le) fun i _ => amp_rate (hok i)) (Real.exp_pos _).le
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        · congr 1; unfold nPin; rw [Finset.card_filter]
        · exact Finset.prod_congr rfl fun i _ => by unfold okRate; rw [if_pos (hok i)]

/-! ### the graph factor -/

theorem edgeX_le {R : Node → Prop} {G : Graph} (hG : GraphOk R G) (Q : Box) (b : Fin 3 → ℝ) : G.edgeX Q b ≤ 24 * n3 b * (G.full Q).card := by
  unfold Graph.edgeX
  refine (Finset.sum_le_card_nsmul _ _ (24 * n3 b) fun e he => ?_).trans (le_of_eq (by rw [nsmul_eq_mul]; ring))
  have hE := (Finset.mem_filter.1 he).1
  have h1 := B_3_1_loc hG hE true
  have h2 := B_3_1_loc hG hE false
  simp only [Graph.end_, if_true, Bool.false_eq_true, if_false] at h1 h2
  have hn : |(G.ne e : ℝ)| ≤ 1 := by rcases hG.lab e hE with h | h | h <;> rw [h] <;> norm_num
  have s : ∀ x y z : ℤ, |x - z| ≤ 4 → |y - z| ≤ 4 → |((x - y : ℤ) : ℝ)| ≤ 8 := fun x y z a c => by
    have : |x - y| ≤ 8 := by rw [abs_le] at *; constructor <;> omega
    exact_mod_cast this
  have d1 := s _ _ _ h1.1 h2.1
  have d2 := s _ _ _ h1.2.1 h2.2.1
  have d3 : |(G.node (G.hd e)).time - (G.node (G.tl e)).time| ≤ 8 := by
    have a := abs_le.1 h1.2.2; have c := abs_le.1 h2.2.2; rw [abs_le]; constructor <;> linarith
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have n0 := n3_nonneg b
  have p : ∀ {x : ℝ} (i : Fin 3), |x| ≤ 8 → |x * b i| ≤ 8 * n3 b := fun i hx => by
    rw [abs_mul]; exact mul_le_mul hx (abs_le_n3 b i) (abs_nonneg _) (by norm_num)
  calc _ ≤ 1 * (8 * n3 b + 8 * n3 b + 8 * n3 b) := by
        refine mul_le_mul hn ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (p 0 d1) (p 1 d2))) (p 2 d3))) (abs_nonneg _) zero_le_one
    _ = _ := by ring

/-- `g^{-|m|}·g^{M} ≤ 1` when `M ≥ |m|` -/
theorem gPow_mul_le {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) {m : ℤ} {M : ℕ} (hz : g = 0 → m = 0) (hM : |m| ≤ (M : ℤ)) : gPow g m * er (g ^ M) ≤ 1 := by
  unfold gPow
  split
  · rw [one_mul, er, ENNReal.ofReal_le_one]; exact pow_le_one₀ h0 h1
  · next hm =>
    have hg : 0 < g := lt_of_le_of_ne h0 fun h => hm (hz h.symm)
    have hM' : m.natAbs ≤ M := by have := Int.natCast_natAbs m; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM'
    rw [er, er, ENNReal.ofReal_pow h0, pow_add, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simpa using hg) ENNReal.ofReal_ne_top, one_pow, one_mul]
    exact pow_le_one₀ (zero_le _) (by rw [ENNReal.ofReal_le_one]; exact h1)

/-! ### B.8 -/

/-- the comparison of a sum over histories with the Poisson process -/
theorem kernelF_le {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {Ψ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed}
    {f : FreeList → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) {A : ℝ}
    (h : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), c * weight P g b Ψ Q w w' pres ts ev ≤ er (∏ i, okRate P b Q (ev i)) * er (Real.exp A)) :
    c * kernelF P g b Ψ Q w w' pres f ≤ er (Real.exp (A + 1056 * P.τ * Q.vol)) * EPi P b Q f := by
  have h1 : c * kernelF P g b Ψ Q w w' pres f ≤ er (Real.exp A) * ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, er (∏ i, okRate P b Q (ev i)) * ∫⁻ ts in simplex Q n, f ⟨n, ts, ev⟩ := by
    unfold kernelF
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_const_mul' _ _ hc, ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun ts => ?_
    simp only
    rw [← mul_assoc, mul_comm (er (Real.exp A))]
    exact mul_le_mul_right' (h n ts ev) _
  refine h1.trans ?_
  unfold EPi
  rw [← mul_assoc, er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  have := mul_le_mul_of_nonneg_right (totRate_le P hb Q) Q.hlen.le
  unfold Box.vol; nlinarith

/-- the constant of B.8: it depends on `τ` and `C_μ` only -/
def C8 (P : Params) (Cμ : ℝ) : ℝ := 2 * P.τ * |Cμ| + 1056 * P.τ * 129 ^ 2 + 1056 * P.τ + 24

/-- **Lemma B.8, proved.** Same statement as `B_8`, with `PotOkR`. -/
theorem B_8R (rk : RankRule) (P₀ : Params) (Cμ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P, SameFix P₀ P → Stand Cμ P →
    ∀ (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (Q : Box) (lam : Record) (G : Graph) (ext : ExtB),
      0 ≤ g → g ≤ 1 → n3 b ≤ 1 → PotOkR P.ε₀ Φ → 1 ≤ Q.s → Q.IsCube → GraphOk (fun v => v.In Q) G → WellFormed Q lam →
      totRate P b Q ≤ C * Q.s ^ 2 ∧
      ∀ f : FreeList → ℝ≥0∞,
        (CapsMatch rk Q G lam → (g = 0 → netCount Q lam = 0) → gPow g (netCount Q lam) * ZG P g b Φ ext Q lam G f ≤
          er (Real.exp (C * Q.vol + C * n3 b * (G.full Q).card)) * EPi P b Q f) ∧
        ZG P g b Φ ext Q lam G f ≤ er (Real.exp (C * Q.vol + C * n3 b * (G.full Q).card)) * EPi P b Q f := by
  have t0 := P₀.hτ
  refine ⟨C8 P₀ Cμ, by unfold C8; positivity, ?_⟩
  intro P hP hS g b Φ Q lam G ext g0 g1 hb hΦ hs hQ hG hwf
  have ht : P.τ = P₀.τ := hP.1
  have hC : C8 P₀ Cμ = C8 P Cμ := by unfold C8; rw [ht]
  rw [hC]
  have t := P.hτ
  have hlen : 1 ≤ Q.len := by rw [hQ.2.2.2]; exact hs
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have n0 := n3_nonneg b
  have hX := edgeX_le hG Q b
  have k0 : (0 : ℝ) ≤ (G.full Q).card := Nat.cast_nonneg _
  have fin : cV P Cμ * Q.vol + G.edgeX Q b + 1056 * P.τ * Q.vol ≤ C8 P Cμ * Q.vol + C8 P Cμ * n3 b * (G.full Q).card := by
    have a1 : 24 * n3 b * (G.full Q).card ≤ C8 P Cμ * n3 b * (G.full Q).card := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ n0) k0
      unfold C8; nlinarith [mul_nonneg t.le (abs_nonneg Cμ)]
    have a2 : (cV P Cμ + 1056 * P.τ) * Q.vol ≤ C8 P Cμ * Q.vol := by
      refine mul_le_mul_of_nonneg_right ?_ v0
      unfold C8 cV; nlinarith
    nlinarith
  refine ⟨?_, fun f => ?_⟩
  · have hL : (Q.L1 : ℝ) ≤ 129 * Q.s := by
      have := (abs_le.1 hQ.2.2.1).2; norm_num [b₀] at this; linarith
    have hL2 : (Q.L2 : ℝ) = Q.L1 := by rw [hQ.2.1]
    refine (totRate_le P hb Q).trans ?_
    rw [hL2]
    have : (Q.L1 : ℝ) * Q.L1 ≤ 129 ^ 2 * Q.s ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) Q.L1]
    calc _ ≤ 1056 * P.τ * (129 ^ 2 * Q.s ^ 2) := by gcongr
      _ = 1056 * P.τ * 129 ^ 2 * Q.s ^ 2 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold C8; nlinarith [mul_nonneg t.le (abs_nonneg Cμ)]
  -- one history, with a prefactor `c` such that `c·g^{nSrc}·g^{pins} ≤ 1`
  have main : ∀ c : ℝ≥0∞, c ≠ ⊤ → (∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight P g b (B.PhiOn Φ Q ext (G.marks fun v => v.In Q)) Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0 → c * er (g ^ (nPin ev + G.nSrc Q)) ≤ 1) →
      c * ZG P g b Φ ext Q lam G f ≤ er (Real.exp (C8 P Cμ * Q.vol + C8 P Cμ * n3 b * (G.full Q).card)) * EPi P b Q f := by
    intro c hc h
    unfold ZG
    rw [← mul_assoc]
    refine (kernelF_le hb (A := cV P Cμ * Q.vol + G.edgeX Q b) (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) ?_).trans
      (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 fin)) _)
    intro n ts ev
    by_cases hw : weight P g b (B.PhiOn Φ Q ext (G.marks fun v => v.In Q)) Q lam.wlo lam.whi (presG Q lam G) ts ev = 0
    · rw [hw, mul_zero]; exact zero_le _
    have h1 := weight_le hS g0 hb hΦ hlen ext (G.marks fun v => v.In Q) lam.wlo lam.whi (presG Q lam G) ts ev
    calc _ ≤ c * er (g ^ G.nSrc Q * Real.exp (G.edgeX Q b)) * (er (g ^ nPin ev) * er (∏ i, okRate P b Q (ev i)) * er (Real.exp (cV P Cμ * Q.vol))) := by gcongr
      _ = (c * er (g ^ (nPin ev + G.nSrc Q))) * (er (∏ i, okRate P b Q (ev i)) * (er (Real.exp (cV P Cμ * Q.vol)) * er (Real.exp (G.edgeX Q b)))) := by
          have q1 : er (g ^ G.nSrc Q * Real.exp (G.edgeX Q b)) = er (g ^ G.nSrc Q) * er (Real.exp (G.edgeX Q b)) := ENNReal.ofReal_mul (by positivity)
          have q2 : er (g ^ (nPin ev + G.nSrc Q)) = er (g ^ nPin ev) * er (g ^ G.nSrc Q) := by rw [pow_add]; exact ENNReal.ofReal_mul (by positivity)
          rw [q1, q2]; ring
      _ ≤ 1 * (er (∏ i, okRate P b Q (ev i)) * (er (Real.exp (cV P Cμ * Q.vol)) * er (Real.exp (G.edgeX Q b)))) := mul_le_mul_right' (h n ts ev hw) _
      _ = _ := by rw [one_mul, er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ⟨fun hcap hz => main _ ?_ ?_, ?_⟩
  · unfold gPow; split
    · exact ENNReal.one_ne_top
    · next hm =>
      have hg : 0 < g := lt_of_le_of_ne g0 fun h => hm (hz h.symm)
      exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simpa using hg))
  · intro n ts ev hw
    exact gPow_mul_le g0 g1 hz (B_5_1_marked hG (fun _ h => h) hcap (fun a ha => (hwf a ha).1) hw).2.1
  · have := main 1 ENNReal.one_ne_top fun n ts ev _ => by rw [one_mul, er, ENNReal.ofReal_le_one]; exact pow_le_one₀ g0 g1
    rwa [one_mul] at this

#print axioms B_8R
end FH.BR
