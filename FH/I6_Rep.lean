/-
I6_Rep. Two tools for the joining terms of (H22).
* `rep_of_controls`: a `PairRep` is no more than a bound: if both primitives
  are bounded, `Controls G H z m` gives `PairRep G H z m`, because the
  supremum over intervals is attained up to a factor.
* `comb`: a readout which is a real combination of samples, and `comb_probe`:
  its probe constant is the largest partial sum over an interval.
-/
import FH.J86M_Representation
import FH.C86Z_Readout

open MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace FH.I6
open Classical FH.J86M

/-- the largest increment -/
def top (G : ℝ → ℝ → ℝ) : ℝ := sSup {x | ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ x = |G s t|}

theorem top_bounds {G : ℝ → ℝ → ℝ} {b : ℝ} (h : Bounds G b) : Bounds G (top G) := by
  intro s t h0 h1 h2
  exact le_csSup ⟨b, by rintro _ ⟨s,t,a,b',c,rfl⟩; exact h s t a b' c⟩ ⟨s,t,h0,h1,h2,rfl⟩

theorem top_near {G : ℝ → ℝ → ℝ} {x : ℝ} (h : x < top G) : ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ x < |G s t| := by
  have hn : {x | ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ x = |G s t|}.Nonempty := ⟨|G 0 0|, 0, 0, le_rfl, le_rfl, zero_le_one, rfl⟩
  obtain ⟨_,⟨s,t,a,b,c,rfl⟩,h⟩ := exists_lt_of_lt_csSup hn h
  exact ⟨s,t,a,b,c,h⟩

/-- **a representation from a bound** -/
theorem rep_of_controls {G H : ℝ → ℝ → ℝ} {z : ℂ} {m b c : ℝ} (hG : Bounds G b) (hH : Bounds H c) (hm : 0 ≤ m)
    (h : Controls G H z m) : PairRep G H z m := by
  have h1 := top_bounds hG
  have h2 := top_bounds hH
  have hz := h _ _ h1 h2
  rcases h1.nonneg.eq_or_lt with g0 | g0
  · rw [← g0, zero_mul, mul_zero] at hz
    rw [norm_le_zero_iff.1 hz]; exact PairRep.empty hm
  rcases h2.nonneg.eq_or_lt with k0 | k0
  · rw [← k0, mul_zero, mul_zero] at hz
    rw [norm_le_zero_iff.1 hz]; exact PairRep.empty hm
  let q : ℕ → ℝ := fun n => 1 - 1/((n:ℝ)+2)
  have q0 (n : ℕ) : 0 < q n := by
    have : (1:ℝ)/((n:ℝ)+2) < 1 := by rw [div_lt_one (by positivity)]; have := (Nat.cast_nonneg (α := ℝ) n); linarith
    simp only [q]; linarith
  have q1 (n : ℕ) : q n < 1 := by have : (0:ℝ) < 1/((n:ℝ)+2) := by positivity
                                  simp only [q]; linarith
  have ql : Tendsto q atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := this.const_sub 1
    rw [sub_zero] at h2
    exact h2
  refine PairRep.limit (fun _ => z) (fun n => m / (q n * q n)) (fun n => ?_) tendsto_const_nhds ?_
  · obtain ⟨s,t,a1,a2,a3,a4⟩ := top_near (show q n * top G < top G by nlinarith [q1 n])
    obtain ⟨s',t',b1,b2,b3,b4⟩ := top_near (show q n * top H < top H by nlinarith [q1 n])
    have p1 : 0 < q n * top G := mul_pos (q0 n) g0
    have p2 : 0 < q n * top H := mul_pos (q0 n) k0
    have n1 : (G s t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun e => by rw [e, abs_zero] at a4; linarith
    have n2 : (H s' t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun e => by rw [e, abs_zero] at b4; linarith
    have A := PairRep.atom (z / (G s t * H s' t')) (Leg.point (G := G) s t a1 a2 a3) (Leg.point (G := H) s' t' b1 b2 b3)
    have e : z / (G s t * H s' t') * G s t * H s' t' = z := by field_simp
    rw [e] at A
    refine A.cap ?_
    rw [mul_one, mul_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      div_le_div_iff₀ (mul_pos (p1.trans a4) (p2.trans b4)) (mul_pos (q0 n) (q0 n))]
    calc ‖z‖ * (q n * q n) ≤ m * (top G * top H) * (q n * q n) := mul_le_mul_of_nonneg_right hz (mul_pos (q0 n) (q0 n)).le
      _ = m * ((q n * top G) * (q n * top H)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul a4.le b4.le p2.le (p1.trans a4).le) hm
  · have := (tendsto_const_nhds (x := m)).div (ql.mul ql) (by norm_num)
    simpa using this

/-- the same with the constant first leg -/
theorem rep_one {H : ℝ → ℝ → ℝ} {z : ℂ} {m c : ℝ} (hH : Bounds H c) (hm : 0 ≤ m) (h : ∀ c', Bounds H c' → ‖z‖ ≤ m * c') :
    PairRep (fun _ _ => 1) H z m :=
  rep_of_controls (b := 1) (fun _ _ _ _ _ => by simp) hH hm fun b c' hb hc => (h c' hc).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc.nonneg (by simpa using hb 0 0 le_rfl le_rfl zero_le_one)) hm)

/-! ### combinations of samples -/
section comb
open FH.C86Z
variable {J : ℕ} {T L : Type} [Fintype L]

/-- in the slot t the combination of the samples at u t l with the weights g t l -/
def comb (J : ℕ) (g u : T → L → ℝ) (hu : ∀ t l, 0 ≤ u t l ∧ u t l ≤ J) : Readout J T where
  read t f := ((∑ l, g t l * f (u t l) : ℝ) : ℂ)
  congr t f f' h := by rw [Finset.sum_congr rfl fun l _ => by rw [h _ (hu t l).1 (hu t l).2]]
  zero t := by simp
  add t f f' _ _ := by rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun l _ => by ring

theorem comb_ind (g u : T → L → ℝ) (hu) (t : T) (I : Set ℝ) (a : ℝ) :
    ‖(comb J g u hu).read t (I.indicator fun _ => a)‖ = |∑ l, if u t l ∈ I then g t l else 0| * |a| := by
  change ‖((∑ l, g t l * I.indicator (fun _ => a) (u t l) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, ← abs_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [Set.indicator_apply]; split_ifs <;> simp

theorem comb_meas (g u : T → L → ℝ) (hu) {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) (t : T) :
    Measurable fun ω => (comb J g u hu).read t (f ω) :=
  Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun l _ => (hf.comp (measurable_id.prodMk measurable_const)).const_mul _)
end comb

/-- a set of consecutive numbers: the increments over it telescope -/
theorem tele {G : ℝ → ℝ → ℝ} (hG : Increments G) (x : ℕ → ℝ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, ∀ l, i ≤ l → l ≤ j → l ∈ S) (hn : S.Nonempty) :
    ∑ l ∈ S, G (x l) (x (l+1)) = G (x (S.min' hn)) (x (S.max' hn + 1)) := by
  have e : S = Finset.Ico (S.min' hn) (S.max' hn + 1) := by
    ext l
    rw [Finset.mem_Ico, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨S.min'_le l h, S.le_max' l h⟩, fun h => hS _ (S.min'_mem hn) _ (S.max'_mem hn) l h.1 h.2⟩
  have key (a n : ℕ) : ∑ l ∈ Finset.Ico a (a+n), G (x l) (x (l+1)) = G (x a) (x (a+n)) := by
    induction n with
    | zero => have := hG (x a) (x a) (x a); simp; linarith
    | succ n ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih, hG]
  have h : S.min' hn ≤ S.max' hn := S.min'_le _ (S.max'_mem hn)
  have k := key (S.min' hn) (S.max' hn + 1 - S.min' hn)
  rw [show S.min' hn + (S.max' hn + 1 - S.min' hn) = S.max' hn + 1 by omega, ← e] at k
  exact k

#print axioms rep_of_controls
#print axioms rep_one
#print axioms tele
end FH.I6
