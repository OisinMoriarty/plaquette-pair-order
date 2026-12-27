/-
FH.R6_C2: **Lemma C.2, (C2), is a THEOREM for the path model `pmC`** (`crudeC`): for every cube (also with a face at the seam), every record, every balanced mark list well inside, every `0 ≤ g ≤ 1`, `|y| ≤ 1/8`, with the explicit constant `cC2`.
The proof counts labels instead of operator norms: at most `528 |B_Q|` free events per time, `4^{|B_Q|}` words at the seam, ordered times. The marks and the exterior actions only restrict. No axioms, no `sorry`.
-/
import FH.R6_C2w
import FH.R6_Cls
import FH.HX_WN
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open FH.B (gPow)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma cellR_t (x : Pl d) {t : ℝ} (h0 : 0 < t) (h1 : t < J) : (pos (cellR (x, t) : RC d J)).1 = ((x.1 : ℕ) : ℝ) ∧ (pos (cellR (x, t) : RC d J)).2.1 = ((x.2 : ℕ) : ℝ) ∧ |(pos (cellR (x, t) : RC d J)).2.2 - t| ≤ 1 / 2 := by
  have f0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 h0.le
  have f1 : ⌊t⌋ < J := by have := (Int.floor_le t).trans_lt h1; exact_mod_cast this
  have fl := Int.floor_le t; have fu := Int.lt_floor_add_one t
  unfold cellR
  split_ifs with h
  · have h' : t = ⌊t⌋ := by have := Int.self_sub_floor t; simp only at h; rw [h] at this; linarith
    have g0 : 0 < ⌊t⌋ := by rw [h'] at h0; exact_mod_cast h0
    refine ⟨by simp [pos], by simp [pos], ?_⟩
    simp only [pos, reduceCtorEq, if_true]
    rw [FH.R5.tj_real (by omega) (by omega)]; push_cast
    rw [show (⌊t⌋ : ℝ) - 1 + 1 / 2 + 1 / 2 - t = 0 by linarith]; norm_num
  · refine ⟨by simp [pos], by simp [pos], ?_⟩
    simp only [pos, reduceCtorEq, if_false, add_zero]
    rw [FH.R5.tj_real f0 f1, abs_le]; constructor <;> linarith
/-- a point in a cell at positive depth is interior -/
lemma dep_in (Q : Box) (x : Pl d) (t : ℝ) (h0 : 0 < t) (h1 : t < J) (h : 0 < dep Q (cellR (J := J) (x, t))) : inS Q x ∧ inT Q J t := by
  obtain ⟨p1, p2, p3⟩ := cellR_t (J := J) x h0 h1
  unfold dep at h; dsimp only [rlc] at h; rw [p1, p2] at h
  obtain ⟨a, b⟩ := lt_min_iff.1 (sub_pos.1 h)
  obtain ⟨b, c⟩ := lt_min_iff.1 b
  refine ⟨⟨by linarith only [a], by linarith only [b]⟩, ?_⟩
  have := cdf_tri (p := J) dpos ((pos (cellR (x, t) : RC d J)).2.2 - (Q.t0 + Q.len / 2)) (t - (pos (cellR (x, t) : RC d J)).2.2)
  rw [show (pos (cellR (x, t) : RC d J)).2.2 - (Q.t0 + Q.len / 2) + (t - (pos (cellR (x, t) : RC d J)).2.2) = t - (Q.t0 + Q.len / 2) by ring] at this
  have h2 := cdf_le (p := J) dpos (t - (pos (cellR (x, t) : RC d J)).2.2)
  rw [abs_sub_comm] at h2
  unfold inT; linarith
lemma nabs_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) : (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
/-! ## occupation -/
lemma int_ind {A : Set ℝ} (mA : MeasurableSet A) {b l : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l) (v : volume (A ∩ Set.Ioo 0 b) ≤ ENNReal.ofReal l) {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 b)
    (h1 : ∀ t ∈ A, F t ≤ 2) (h2 : ∀ t ∉ A, F t ≤ 0) : ∫ t in (0:ℝ)..b, F t ≤ 2 * l := by
  have v' : volume (A ∩ Set.Ioc 0 b) ≤ ENNReal.ofReal l := by
    refine le_trans (measure_mono (t := (A ∩ Set.Ioo 0 b) ∪ {b}) fun t ht => ?_) ((measure_union_le _ _).trans (by rw [Real.volume_singleton, add_zero]; exact v))
    rcases ht.2.2.eq_or_lt with h | h
    · exact .inr h
    · exact .inl ⟨ht.1, ht.2.1, h⟩
  have i2 : IntervalIntegrable (A.indicator fun _ => (2:ℝ)) volume 0 b := (intervalIntegrable_const (c := (2:ℝ))).mono_fun' ((measurable_const.indicator mA).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => by
    by_cases h : t ∈ A <;> simp [h])
  have e : (∫ t in (0:ℝ)..b, F t) ≤ ∫ t in (0:ℝ)..b, A.indicator (fun _ => (2:ℝ)) t := intervalIntegral.integral_mono_on hb hF i2 fun t _ => by
    by_cases h : t ∈ A
    · rw [Set.indicator_of_mem h]; exact h1 t h
    · rw [Set.indicator_of_notMem h]; exact h2 t h
  refine e.trans ?_
  rw [intervalIntegral.integral_of_le hb, integral_indicator mA, setIntegral_const, Measure.real, Measure.restrict_apply mA, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hl v') (by norm_num)
lemma ocR_bd' (Q : Box) (hl : Q.len < J) (ω : Hs d) (S : Pl d → ℝ → Prop) (hS : ∀ x, MeasurableSet {t | S x t}) (h : ∀ x t, S x t → inS Q x ∧ inT Q J t) : 0 ≤ ocR J ω S ∧ ocR J ω S ≤ 2 * (bs Q d).card * Q.len := by
  classical
  have nn : ∀ a : Letter, (0:ℝ) ≤ a.n ∧ (a.n:ℝ) ≤ 2 := fun a => by have := n_le a; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  unfold ocR
  constructor
  · refine Finset.sum_nonneg fun x _ => intervalIntegral.integral_nonneg J0 fun t _ => ?_
    by_cases q : S x t
    · rw [if_pos q]; exact (nn _).1
    · rw [if_neg q]
  · refine (Finset.sum_le_sum (g := fun x => if x ∈ bs Q d then 2 * Q.len else 0) fun x _ => ?_).trans (le_of_eq ?_)
    · dsimp only
      by_cases hx : inS Q x
      · rw [if_pos (mem_bs.2 hx)]
        refine int_ind (inT_meas (J := J) Q) J0 Q.hlen.le (inT_vol Q hl) (vl_int ω x _ (hS x) _ _) (fun t _ => ?_) fun t ht => ?_
        · by_cases q : S x t
          · rw [if_pos q]; exact (nn _).2
          · rw [if_neg q]; norm_num
        · rw [if_neg fun q => ht (h x t q).2]
      · rw [if_neg fun q => hx (mem_bs.1 q)]
        have : ∀ t, ¬ S x t := fun t q => hx (h x t q).1
        simp [this]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
lemma ocR_bd (Q : Box) (hl : Q.len < J) (ω : Hs d) : 0 ≤ ocR J ω (fun x t => inS Q x ∧ inT Q J t) ∧ ocR J ω (fun x t => inS Q x ∧ inT Q J t) ≤ 2 * (bs Q d).card * Q.len :=
  ocR_bd' Q hl ω _ (reg_meas Q) fun _ _ h => h
/-! ## the weight -/
theorem wt_le {P : Params} (hτ : 0 ≤ P.τ) (hor : Bool) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) {Q : Box} (hl : Q.len < J) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) (hd : 2 ≤ d)
    {G : Finset (MkB d J)} (bG : BalB G) (dG : ∀ z ∈ G, 0 < dep Q z.cell) {e : ExB d J} (hR : Rok Q e) (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i)) (hc : Can J (glu Q G e c t)) (hK : Kin Q J e.1 e.2.1 (glu Q G e c t)) (K : ℕ)
    (hKi : K = (open Classical in (Finset.univ.filter fun i => isMv ((glu Q G e c t).1.2.2 i) = true ∧ inA Q J ((glu Q G e c t).2 i, (glu Q G e c t).1.2.2 i)).card)) :
    Din P g Q J (glu Q G e c t) * er (‖wiT Q P hor J y (glu Q G e c t)‖ * Real.exp K) ≤
      er (g ^ (netCount Q (rcB Q e)).natAbs * ((10 * P.τ) ^ c.1.1 * Real.exp ((2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len)))) := by
  classical
  set ω := glu Q G e c t with hω
  have pm := acs_glu Q G e c t
  let f : ℝ × Ac d → ℝ := fun a => if inA Q J a then Fa P g hor y a.2 else 1
  let h : ℝ × Ac d → ℤ := fun a => if inA Q J a then dnA a.2 else 0
  have inI : ∀ i, inA Q J (t i, (Sum.inl (c.1.2.2 i) : Ac d)) := fun i => ⟨ht i, c.2.2 i⟩
  have inG : ∀ z ∈ G, ∀ a, z.act = some a → inA Q J a := fun z hz a ha => mark_in ha (dG z hz) (dep_in Q)
  -- the net count
  have net : netCount Q (rcB Q e) = ∑ i, dnA (Sum.inl (c.1.2.2 i) : Ac d) + ∑ z ∈ G, z.src := by
    have ha : acs e.2.2.1 = (acs ω).filter fun a => ¬ inA Q J a := by
      have l0 : ((acs e.2.2.1 ++ (List.ofFn fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) ++ unB G).filter fun a => ¬ inA Q J a) = acs e.2.2.1 := by
        rw [List.filter_append, List.filter_append, List.filter_eq_self.2 fun a ha => by simpa using hR.out a ha, List.filter_eq_nil_iff.2 fun a ha => ?_, List.filter_eq_nil_iff.2 fun a ha => ?_, List.append_nil, List.append_nil]
        · unfold unB at ha; obtain ⟨z, hz, hza⟩ := List.mem_filterMap.1 ha
          simpa using inG z (Finset.mem_toList.1 hz) a hza
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; simpa using inI i
      have s1 : ∀ {ω : Hs d}, Can J ω → (acs ω).Pairwise fun a b => key a < key b := fun {ω} hc => List.pairwise_ofFn.2 fun i j hij => hc.ord hij
      refine FH.PD.perm_eq (fun a b p q => absurd p (lt_asymm q)) ?_ (s1 hR.can) ((s1 hc).filter _)
      rw [← l0]; exact (pm.filter _).symm
    rw [net_eq hl h1 h2 hd hc hK ha]
    rw [su_acs ω h, (pm.map h).sum_eq, List.map_append, List.map_append, List.sum_append, List.sum_append, unB_sum, List.map_ofFn, List.sum_ofFn]
    have z1 : ((acs e.2.2.1).map h).sum = 0 := List.sum_eq_zero fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact if_neg (hR.out a ha)
    rw [z1, zero_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => if_pos (inI i)) ?_
    rw [← bG.bal]
    refine Finset.sum_congr rfl fun z hz => ?_
    cases ha : z.act with
    | none => rfl
    | some a => exact if_pos (inG z hz a ha)
  -- the product
  have prod : ∏ i, f (ω.2 i, ω.1.2.2 i) ≤ (10 * P.τ) ^ c.1.1 * g ^ (netCount Q (rcB Q e)).natAbs ∧ 0 ≤ ∏ i, f (ω.2 i, ω.1.2.2 i) := by
    have T0 : 0 ≤ 10 * P.τ := by linarith
    rw [pr_acs ω f, (pm.map f).prod_eq, List.map_append, List.map_append, List.prod_append, List.prod_append, unB_prod, List.map_ofFn, List.prod_ofFn]
    have z1 : ((acs e.2.2.1).map f).prod = 1 := List.prod_eq_one fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact if_neg (hR.out a ha)
    rw [z1, one_mul]
    have p1 : ∏ i, (f ∘ fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) i ≤ (10 * P.τ) ^ c.1.1 * g ^ ∑ i, (dnA (Sum.inl (c.1.2.2 i) : Ac d)).natAbs := by
      calc _ ≤ ∏ i : Fin c.1.1, 10 * P.τ * g ^ (dnA (Sum.inl (c.1.2.2 i) : Ac d)).natAbs := Finset.prod_le_prod (fun i _ => by show 0 ≤ f _; rw [show f (t i, _) = _ from if_pos (inI i)]; exact (Fa_free hτ g0 hor hy _).1)
            fun i _ => by show f _ ≤ _; rw [show f (t i, _) = _ from if_pos (inI i)]; exact (Fa_free hτ g0 hor hy _).2
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    have p0 : 0 ≤ ∏ i, (f ∘ fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) i := Finset.prod_nonneg fun i _ => by show 0 ≤ f _; rw [show f (t i, _) = _ from if_pos (inI i)]; exact (Fa_free hτ g0 hor hy _).1
    have p2 : ∏ z ∈ G, z.act.elim 1 f = g ^ ∑ z ∈ G, z.src.natAbs := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun z hz => ?_
      cases ha : z.act with
      | none =>
        cases z with
        | un x u a₁ a₂ s => cases ha
        | ps x j => simp [MkB.src]
        | ed c nm hd => simp [MkB.src]
      | some a => exact (if_pos (inG z hz a ha)).trans (Fa_mark P g0 g1 hor y ha (bG.src z hz))
    rw [p2]
    refine ⟨?_, mul_nonneg p0 (pow_nonneg g0 _)⟩
    calc _ ≤ (10 * P.τ) ^ c.1.1 * g ^ (∑ i, (dnA (Sum.inl (c.1.2.2 i) : Ac d)).natAbs) * g ^ ∑ z ∈ G, z.src.natAbs := mul_le_mul_of_nonneg_right p1 (pow_nonneg g0 _)
      _ = (10 * P.τ) ^ c.1.1 * g ^ (∑ i, (dnA (Sum.inl (c.1.2.2 i) : Ac d)).natAbs + ∑ z ∈ G, z.src.natAbs) := by rw [pow_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g0 g1 ?_) (pow_nonneg T0 _)
        rw [net]
        refine (Int.natAbs_add_le _ _).trans (add_le_add (nabs_sum _ _) (nabs_sum _ _))
  obtain ⟨prod, pr0⟩ := prod
  -- the exponentials
  obtain ⟨o0, o1⟩ := ocR_bd Q hl ω
  set oc := ocR J ω fun x t => inS Q x ∧ inT Q J t with hoc
  have vol : Q.vol = (bs Q d).card * Q.len := by rw [bs_card Q h1 h2]; unfold Box.vol; push_cast; ring
  have V0 : 0 ≤ Q.vol := by rw [vol]; have := Q.hlen; positivity
  have am0 : ∀ a : Ac d, 0 ≤ am P g a := fun a => by
    cases a with
    | inl e => obtain ⟨e, he⟩ := e; cases e <;> simp only [am, amplitude] <;> positivity
    | inr p => simp only [am]; split_ifs <;> [exact g0; exact zero_le_one]
  have A0 : 0 ≤ ∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1 := Finset.prod_nonneg fun i _ => by split_ifs <;> [exact am0 _; exact zero_le_one]
  have split : ((∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * Real.exp (P.τ * P.μ * oc)) * (‖wiT Q P hor J y ω‖ * Real.exp K) =
      (∏ i, f (ω.2 i, ω.1.2.2 i)) * Real.exp (P.τ * P.μ * oc + (y 2).re * (oc - P.ν * Q.vol)) := by
    have k1 : Real.exp K = ∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then (if isMv (ω.1.2.2 i) = true then Real.exp 1 else 1) else 1 := by
      rw [show (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then (if isMv (ω.1.2.2 i) = true then Real.exp 1 else 1) else 1) = ∏ i, if isMv (ω.1.2.2 i) = true ∧ inA Q J (ω.2 i, ω.1.2.2 i) then Real.exp 1 else 1 from
        Finset.prod_congr rfl fun i _ => by by_cases a : inA Q J (ω.2 i, ω.1.2.2 i) <;> by_cases b : isMv (ω.1.2.2 i) = true <;> simp [a, b]]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hKi, ← Real.exp_nat_mul, mul_one]
    have k2 : ‖wiT Q P hor J y ω‖ = (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then ‖ta hor y (ω.1.2.2 i)‖ else 1) * Real.exp ((y 2).re * (oc - P.ν * Q.vol)) := by
      unfold wiT; rw [norm_mul, norm_prod, Complex.norm_exp]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
      · congr 1; rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
    have k3 : ∏ i, f (ω.2 i, ω.1.2.2 i) = (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then ‖ta hor y (ω.1.2.2 i)‖ else 1) *
        ∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then (if isMv (ω.1.2.2 i) = true then Real.exp 1 else 1) else 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [f, Fa]; split_ifs <;> simp
    rw [k3, ← k1, k2, Real.exp_add]; ring
  have ex : P.τ * P.μ * oc + (y 2).re * (oc - P.ν * Q.vol) ≤ (2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len) := by
    rw [← vol]
    have o1' : oc ≤ 2 * Q.vol := by rw [vol]; linarith
    have hy2 : |(y 2).re| ≤ 1 / 8 := (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm y 2).trans hy)
    have a1 : P.τ * P.μ * oc ≤ P.τ * |P.μ| * (2 * Q.vol) := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) hτ) o1' o0 (by positivity)
    have a2 : (y 2).re * (oc - P.ν * Q.vol) ≤ 1 / 8 * (2 * Q.vol + |P.ν| * Q.vol) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul hy2 ((abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg o0]) (by rw [abs_mul, abs_of_nonneg V0]))) (abs_nonneg _) (by norm_num)
    have := mul_nonneg (abs_nonneg P.ν) V0
    nlinarith
  unfold Din
  rw [← hoc, ← ENNReal.ofReal_mul (mul_nonneg A0 (Real.exp_pos _).le), split]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((10 * P.τ) ^ c.1.1 * g ^ (netCount Q (rcB Q e)).natAbs) * Real.exp ((2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len)) :=
        mul_le_mul prod (Real.exp_le_exp.2 ex) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring
/-! ## counting -/
/-- free events with all sites in the base -/
abbrev Es (Q : Box) (d : ℕ) [NeZero d] := {e : EvT d // ∀ u ∈ uo (Sum.inl e : Ac d), inS Q u.1}
instance (Q : Box) : Finite (Es Q d) := Subtype.finite
lemma Es_card (Q : Box) : Nat.card (Es Q d) ≤ 528 * (bs Q d).card := by
  classical
  let Φ : Es Q d → bs Q d × ((Bool × Letter × Letter × Letter × Letter) ⊕ (Letter × Letter)) := fun e => match e with
    | ⟨⟨.move x h a b a' b', he⟩, h'⟩ => (⟨tp d x, mem_bs.2 (h' (tp d x, a, a') (by simp [uo, FreeEvent.units]))⟩, .inl (h, a, b, a', b'))
    | ⟨⟨.pin x a a', he⟩, h'⟩ => (⟨tp d x, mem_bs.2 (h' (tp d x, a, a') (by simp [uo, FreeEvent.units]))⟩, .inr (a, a'))
  have inj : Function.Injective Φ := by
    rintro ⟨⟨e, he⟩, h'⟩ ⟨⟨f, hf⟩, h''⟩ h
    have ti : ∀ {x y : Site}, x ∈ (FHG.tbox d 1).sites → y ∈ (FHG.tbox d 1).sites → tp d x = tp d y → x = y := fun hx hy h => tp_injOn (d := d) (FHG.tbox d 1) (le_refl d) (le_refl d) hx hy h
    have oe := evo_mem.1 he; have of := evo_mem.1 hf
    cases e with
    | move x k a b a' b' =>
      cases f with
      | move y k₂ a₂ b₂ a₂' b₂' =>
        simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq, Sum.inl.injEq] at h
        obtain ⟨h0, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain rfl := ti oe.1 of.1 h0; rfl
      | pin y a₂ a₂' => simp [Φ] at h
    | pin x a a' =>
      cases f with
      | move y k₂ a₂ b₂ a₂' b₂' => simp [Φ] at h
      | pin y a₂ a₂' =>
        simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨h0, rfl, rfl⟩ := h
        obtain rfl := ti oe.1 of.1 h0; rfl
  have := Nat.card_le_card_of_injective Φ inj
  refine this.trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe]
  have : Fintype.card ((Bool × Letter × Letter × Letter × Letter) ⊕ (Letter × Letter)) = 528 := by decide +kernel
  rw [this, mul_comm]
/-- sums over the labels of the interior -/
lemma Lin_sum (Q : Box) (b : ℕ → ℝ≥0∞) : ∑' c : Lin Q J d, b c.1.1 ≤ ∑' n : ℕ, (4 ^ (bs Q d).card * (528 * (bs Q d).card) ^ n : ℕ) * b n := by
  classical
  haveI : Fintype (Es Q d) := Fintype.ofFinite _
  let Φ : Lin Q J d → Σ n : ℕ, (bs Q d → Letter) × (Fin n → Es Q d) := fun c => ⟨c.1.1, fun x => c.1.2.1 x.1, fun i => ⟨c.1.2.2 i, c.2.2 i⟩⟩
  have inj : Function.Injective Φ := by
    rintro ⟨⟨n, α, ev⟩, h1, h2⟩ ⟨⟨m, β, ev'⟩, h1', h2'⟩ h
    obtain rfl : n = m := congrArg Sigma.fst h
    have h := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have a := congrArg Prod.fst h; have b := congrArg Prod.snd h
    have hα : α = β := funext fun x => by
      by_cases hx : x ∈ bs Q d
      · exact congrFun a ⟨x, hx⟩
      · have ns : ¬ seam Q J x := fun q => hx (mem_bs.2 q.1)
        exact (h1 x ns).trans (h1' x ns).symm
    have hev : ev = ev' := funext fun i => congrArg Subtype.val (congrFun b i)
    subst hα; subst hev; rfl
  have k1 : ∑' c : Lin Q J d, b c.1.1 ≤ ∑' p : (Σ n : ℕ, (bs Q d → Letter) × (Fin n → Es Q d)), b p.1 := ENNReal.tsum_comp_le_tsum_of_injective inj fun p => b p.1
  refine k1.trans ?_
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [tsum_fintype]
  show ∑ _ : (bs Q d → Letter) × (Fin n → Es Q d), b n ≤ _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_right' ?_ _
  have k : Fintype.card (Es Q d) ≤ 528 * (bs Q d).card := by rw [← Nat.card_eq_fintype_card]; exact Es_card Q
  have l4 : Fintype.card Letter = 4 := by decide
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, l4]
  exact Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k n))
/-- volume of the ordered times in the interval -/
lemma simp_vol (Q : Box) (hl : Q.len < J) (n : ℕ) : volume {t : Fin n → ℝ | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)} ≤ ENNReal.ofReal (Q.len ^ n / n.factorial) := by
  classical
  let A : Set ℝ := {t | inT Q J t} ∩ Set.Ioo 0 (J:ℝ)
  have mA : MeasurableSet A := (inT_meas Q).inter measurableSet_Ioo
  let Ψ : Multiset (ℝ × Unit) → ℝ≥0∞ := fun m => if ∀ p ∈ m, inT Q J p.1 then 1 else 0
  have ms : ∀ (ts : Fin n → ℝ) (ev : Fin n → Unit), (∀ p ∈ HX.Sh.ms ts ev, inT Q J p.1) ↔ ∀ i, inT Q J (ts i) := fun ts ev => by
    unfold HX.Sh.ms; simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩
  have mT : MeasurableSet {ts : Fin n → ℝ | ∀ i, inT Q J (ts i)} := mall fun i => by
    have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
    exact mi (inT_meas (J := J) Q)
  have e : ∀ (ev : Fin n → Unit) , (fun ts : Fin n → ℝ => Ψ (HX.Sh.ms ts ev)) = {ts : Fin n → ℝ | ∀ i, inT Q J (ts i)}.indicator 1 := fun ev => by
    funext ts; simp only [Ψ, ms, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  have hΨ : ∀ (n : ℕ) (ev : Fin n → Unit), Measurable fun ts : Fin n → ℝ => Ψ (HX.Sh.ms ts ev) := fun n ev => by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {ts : Fin n → ℝ | ∀ p ∈ HX.Sh.ms ts ev, inT Q J p.1} = {ts | ∀ i, inT Q J (ts i)} := by
      ext ts; unfold HX.Sh.ms; simp only [Set.mem_setOf_eq, Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩
    rw [this]
    exact mall fun i => by
      have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
      exact mi (inT_meas (J := J) Q)
  have o := HX.Sh.ord Ψ hΨ 0 J n
  rw [tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique, e, lintegral_indicator_one mT, lintegral_indicator_one mT, Measure.restrict_apply mT, Measure.restrict_apply mT] at o
  have l : volume ({ts : Fin n → ℝ | ∀ i, inT Q J (ts i)} ∩ HX.Sh.Cb 0 J (Fin n)) ≤ ENNReal.ofReal (Q.len ^ n) := by
    have : {ts : Fin n → ℝ | ∀ i, inT Q J (ts i)} ∩ HX.Sh.Cb 0 J (Fin n) = Set.univ.pi fun _ => A := by
      ext ts; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, HX.Sh.Cb, Set.mem_pi, Set.mem_univ, true_imp_iff, A, Set.mem_Ioo]
      exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [this, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow Q.hlen.le]
    exact pow_le_pow_left' (inT_vol Q hl) n
  have s : {t : Fin n → ℝ | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)} = {ts : Fin n → ℝ | ∀ i, inT Q J (ts i)} ∩ HX.Sh.Sx 0 J n := by
    ext t; exact ⟨fun h => ⟨h.2, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩
  rw [s]
  have f0 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [ENNReal.ofReal_div_of_pos f0, ENNReal.ofReal_natCast, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast n.factorial_ne_zero)) (.inl (ENNReal.natCast_ne_top _)), mul_comm]
  rw [o] at l; exact l
/-! ## (C2) -/
def cC2 (P : Params) : ℝ := 16641 * (2 + 5280 * P.τ + (2 * (P.τ * |P.μ|) + 1 + |P.ν|))
open Classical in
def Kio (Q : Box) (J : ℕ) (ω : Hs d) : ℕ := (Finset.univ.filter fun i => isMv (ω.1.2.2 i) = true ∧ inA Q J (ω.2 i, ω.1.2.2 i)).card
lemma exp_sum (x : ℝ) (hx : 0 ≤ x) : ∑' n : ℕ, er (x ^ n / n.factorial) = er (Real.exp x) := by
  have h : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    have := NormedSpace.expSeries_div_hasSum_exp ℝ x
    rwa [← Real.exp_eq_exp_ℝ] at this
  show ∑' n : ℕ, ENNReal.ofReal (x ^ n / n.factorial) = ENNReal.ofReal (Real.exp x)
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]
theorem crude_pt {P : Params} (hτ : 0 ≤ P.τ) (hor : Bool) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) (Q : CbB d J) {G : Finset (MkB d J)} (bG : BalB G) (dG : ∀ z ∈ G, 0 < dep Q.1 z.cell) (e : ExB d J)
    (h0 : g = 0 → netCount Q.1 (rcB Q.1 e) = 0) :
    gPow g (netCount Q.1 (rcB Q.1 e)) * ∫⁻ ω : HB d J, er (‖wiT Q.1 P hor J y ω.1‖ * Real.exp (Kio Q.1 J ω.1)) ∂kerC P g Q.1 G e ≤ er (Real.exp (cC2 P * Q.1.s ^ 3)) := by
  classical
  obtain ⟨Q, hcu, s1, hsd, hsJ, hL⟩ := Q
  dsimp only at *
  obtain ⟨-, hLL, hLs, hlen⟩ := hcu
  have hl : Q.len < J := by rw [hlen]; linarith
  have h1 : Q.L1 ≤ d := by omega
  have h2 : Q.L2 ≤ d := by omega
  have hd : 2 ≤ d := by
    have : (4:ℝ) ≤ d := by linarith
    have : 4 ≤ d := by exact_mod_cast this
    omega
  by_cases hR : Rok Q e
  swap
  · have : kerC P g Q G e = 0 := if_neg hR
    rw [this, lintegral_zero_measure, mul_zero]; exact zero_le _
  set m := netCount Q (rcB Q e)
  set E := Real.exp ((2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len)) with hE
  let H : Hs d → ℝ≥0∞ := fun ω => er (‖wiT Q P hor J y ω‖ * Real.exp (Kio Q J ω))
  let β : ℕ → ℝ≥0∞ := fun n => er (g ^ m.natAbs * ((10 * P.τ) ^ n * E))
  have mA : MeasurableSet ({ω : Hs d | Can J ω} ∩ {ω | Kin Q J e.1 e.2.1 ω}) := can_meas.inter (Kin_meas Q _ _)
  have T0 : 0 ≤ 10 * P.τ := by linarith
  have key : ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q G e ≤ ∑' c : Lin Q J d, β c.1.1 * er (Q.len ^ c.1.1 / c.1.1.factorial) := by
    rw [show kerC P g Q G e = _ from if_pos hR, lint_val, restrict_withDensity can_meas]
    refine (lintegral_withDensity_le_lintegral_mul _ (Din_meas P g Q) _).trans ?_
    rw [Measure.restrict_restrict can_meas, ← lintegral_indicator mA, lintegral_sum_measure]
    refine ENNReal.tsum_le_tsum fun c => (lintegral_map_le _ _).trans ?_
    have mT : MeasurableSet {t : Fin c.1.1 → ℝ | t ∈ AR.Simp c.1.1 J ∧ ∀ i, inT Q J (t i)} := (AR.simp_meas _ _).inter (mall fun i => by
      have mi : Measurable fun t : Fin c.1.1 → ℝ => t i := measurable_pi_apply i
      exact mi (inT_meas (J := J) Q))
    refine (lintegral_mono_ae (g := fun _ => β c.1.1) ((ae_restrict_iff' mT).2 (ae_of_all _ fun t ht => ?_))).trans ?_
    · by_cases hω : glu Q G e c t ∈ {ω : Hs d | Can J ω} ∩ {ω | Kin Q J e.1 e.2.1 ω}
      · rw [Set.indicator_of_mem hω]
        exact wt_le hτ hor g0 g1 hy hl h1 h2 hd bG dG hR c ht.2 hω.1 hω.2 _ rfl
      · rw [Set.indicator_of_notMem hω]; exact zero_le _
    · rw [lintegral_const, Measure.restrict_apply_univ]; exact mul_le_mul_left' (simp_vol Q hl _) _
  have key2 := key.trans (Lin_sum (d := d) (J := J) Q fun n => β n * er (Q.len ^ n / n.factorial))
  -- the pins
  have pin : ∀ X : ℝ, 0 ≤ X → gPow g m * er (g ^ m.natAbs * X) ≤ er X := fun X hX => by
    unfold gPow
    by_cases hm : m = 0
    · rw [if_pos hm, one_mul, hm]; simp
    · rw [if_neg hm]
      have gp : 0 < g := lt_of_le_of_ne g0 fun h => hm (h0 h.symm)
      show (ENNReal.ofReal g)⁻¹ ^ m.natAbs * ENNReal.ofReal (g ^ m.natAbs * X) ≤ ENNReal.ofReal X
      rw [ENNReal.ofReal_mul (pow_nonneg g0 _), ENNReal.ofReal_pow g0, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 gp).ne' ENNReal.ofReal_ne_top, one_pow, one_mul]
  set S : ℝ := ((bs Q d).card : ℝ) with hS
  have S0 : 0 ≤ S := Nat.cast_nonneg _
  have E0 : 0 < E := Real.exp_pos _
  have l0 := Q.hlen
  have term : ∀ n : ℕ, gPow g m * ((4 ^ (bs Q d).card * (528 * (bs Q d).card) ^ n : ℕ) * (β n * er (Q.len ^ n / n.factorial))) ≤ er (4 ^ (bs Q d).card * E) * er ((5280 * P.τ * S * Q.len) ^ n / n.factorial) := fun n => by
    calc _ = (4 ^ (bs Q d).card * (528 * (bs Q d).card) ^ n : ℕ) * ((gPow g m * β n) * er (Q.len ^ n / n.factorial)) := by ring
      _ ≤ (4 ^ (bs Q d).card * (528 * (bs Q d).card) ^ n : ℕ) * (er ((10 * P.τ) ^ n * E) * er (Q.len ^ n / n.factorial)) := by
        gcongr; exact pin _ (by positivity)
      _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; rw [← hS]
        rw [show 5280 * P.τ * S * Q.len = (528 * S) * (10 * P.τ) * Q.len by ring, mul_pow (528 * S * (10 * P.τ)) Q.len n, mul_pow (528 * S) (10 * P.τ) n]; ring
  refine (mul_le_mul_left' key2 _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_mul_left, exp_sum _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have L1 : (Q.L1 : ℝ) ≤ 129 * Q.s := by
    have := (abs_le.1 hLs).2; simp only [b₀] at this; norm_num at this; linarith
  have S1 : S ≤ 16641 * Q.s ^ 2 := by
    rw [hS, bs_card Q h1 h2, ← hLL]; push_cast
    have : (0:ℝ) ≤ Q.L1 := Nat.cast_nonneg _
    nlinarith
  have s23 : Q.s ^ 2 ≤ Q.s ^ 3 := pow_le_pow_right₀ s1 (by norm_num)
  have S2 : S ≤ 16641 * Q.s ^ 3 := S1.trans (by linarith)
  have S3 : S * Q.len ≤ 16641 * Q.s ^ 3 := by rw [hlen]; nlinarith
  have f4 : (4:ℝ) ^ (bs Q d).card ≤ Real.exp (2 * S) := by
    have : (4:ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (1:ℝ)
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith
    calc _ ≤ Real.exp 2 ^ (bs Q d).card := pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_nat_mul, hS]; ring_nf
  set B := 2 * (P.τ * |P.μ|) + 1 + |P.ν| with hB
  have B0 : 0 ≤ B := by positivity
  calc _ ≤ Real.exp (2 * S) * E * Real.exp (5280 * P.τ * S * Q.len) := by gcongr
    _ = Real.exp (2 * S + B * (S * Q.len) + 5280 * P.τ * (S * Q.len)) := by rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      have a1 := mul_le_mul_of_nonneg_left S3 B0
      have a2 := mul_le_mul_of_nonneg_left S3 (by positivity : 0 ≤ 5280 * P.τ)
      unfold cC2; rw [← hB]; nlinarith
/-- **(C2) for `pmC`**, as the clause that Part C uses; `ok` = any property that makes a mark list balanced -/
theorem crudeC {P : Params} (hτ : 0 ≤ P.τ) (hor : Bool) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {ok : Finset (pmC d J P hor).Cell → ML (pmC d J P hor) → Prop} (hok : ∀ X G, ok X G → BalB (d := d) (J := J) G) {Cn ys : ℝ} (hC : cC2 P ≤ Cn) (hy : ys ≤ 1 / 8) :
    Crude6 (pmC d J P hor) KiB ok g Cn ys := by
  intro Q e G y oG dG hy' hs h0
  have bG : BalB (d := d) (J := J) G := by
    rcases oG with rfl | h
    · exact ⟨fun z hz => absurd hz (Finset.notMem_empty z), by simp⟩
    · exact hok _ _ h
  have s1 : 1 ≤ Q.1.s := hs
  have p6 : (0:ℝ) < Q.1.s / 6 := by linarith
  have h := crude_pt hτ hor g0 g1 (hy'.trans hy) Q bG (fun z hz => lt_of_lt_of_le p6 (dG z hz).2) e h0
  refine le_trans h (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC ?_)))
  have : 0 ≤ Q.1.s := by linarith
  exact pow_nonneg this 3
end FH.R6
#print axioms FH.R6.wt_le
#print axioms FH.R6.Lin_sum
#print axioms FH.R6.simp_vol
#print axioms FH.R6.crude_pt
#print axioms FH.R6.crudeC
