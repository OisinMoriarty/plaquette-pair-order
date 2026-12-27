/-
FH.W14_Crude. (C2) for probe weights: `R6.wt_le` and `R6.crude_pt` with the field factor of a move replaced by 2 and one
factor exp(|B_Q| len) (the base can be empty). The constant is `cC2 P`, unchanged. The proofs are those of FH.R6_C2 with this replacement.
-/
import FH.R6_C2
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open FH.B (gPow)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.W14.Crude
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
def tq (a : Ac d) : ℝ := if isMv a = true then 2 else 1
lemma tq0 (a : Ac d) : 0 ≤ tq a := by unfold tq; split_ifs <;> norm_num
open Classical in
/-- majorant of a probe weight -/
def wQ (Q : Box) (J : ℕ) (ω : Hs d) : ℝ := (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then tq (ω.1.2.2 i) else 1) * Real.exp (((bs Q d).card : ℝ) * Q.len)
def Fq (P : Params) (g : ℝ) (a : Ac d) : ℝ := am P g a * tq a * (if isMv a = true then Real.exp 1 else 1)
lemma Fq_free {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (e : EvT d) :
    0 ≤ Fq P g (Sum.inl e : Ac d) ∧ Fq P g (Sum.inl e : Ac d) ≤ 10 * P.τ * g ^ (dnA (Sum.inl e : Ac d)).natAbs := by
  have t : tq (Sum.inl e : Ac d) ≤ 2 := by unfold tq; split_ifs <;> norm_num
  have t0 := tq0 (Sum.inl e : Ac d)
  obtain ⟨e, he⟩ := e
  have e3 : Real.exp 1 ≤ 4 := FH.BR.exp_one_le
  cases e with
  | pin x a a' =>
    have ok : pinMove a a' = true := (evo_mem.1 he).2
    have hd : (dnA (Sum.inl ⟨.pin x a a', he⟩ : Ac d)).natAbs = 1 := by
      simp only [dnA, uo, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases a <;> cases a' <;> first | rfl | exact absurd ok (by decide)
    have s2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num)])
    have ham : am P g (Sum.inl ⟨.pin x a a', he⟩ : Ac d) = Real.sqrt 2 * g * P.τ := rfl
    unfold Fq; rw [ham, if_neg (by simp [isMv, FreeEvent.isPin]), hd, mul_one, pow_one]
    have p0 : 0 ≤ Real.sqrt 2 * g * P.τ := by positivity
    refine ⟨mul_nonneg p0 t0, ?_⟩
    calc _ ≤ (2 * g * P.τ) * 2 := mul_le_mul (by gcongr) t t0 (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg g0 hτ]
  | move x h a b a' b' =>
    have ok : ordMove a b a' b' = true := (evo_mem.1 he).2
    have hd : (dnA (Sum.inl ⟨.move x h a b a' b', he⟩ : Ac d)).natAbs = 0 := by
      simp only [dnA, uo, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases a <;> cases b <;> cases a' <;> cases b' <;> first | rfl | exact absurd ok (by decide)
    have ham : am P g (Sum.inl ⟨.move x h a b a' b', he⟩ : Ac d) = P.τ / 2 := rfl
    unfold Fq; rw [ham, if_pos (by simp [isMv, FreeEvent.isPin]), hd, pow_zero, mul_one]
    have e0 := (Real.exp_pos 1).le
    refine ⟨by positivity, ?_⟩
    calc _ ≤ P.τ / 2 * 2 * 4 := mul_le_mul (mul_le_mul_of_nonneg_left t (by positivity)) e3 e0 (by positivity)
      _ ≤ _ := by linarith
/-- a mark: `g` if it has a source -/
lemma Fq_mark (P : Params) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {z : MkB d J} {a} (h : z.act = some a) (hs : |z.src| ≤ 1) :
    Fq P g a.2 = g ^ z.src.natAbs := by
  cases z with
  | un x u a₁ a₂ s =>
    obtain rfl : (u.1, (.inr ([(x, a₁, a₂)], some s, decide (s ≠ 0)) : Ac d)) = a := Option.some.inj h
    have hs' : |s| ≤ 1 := hs
    unfold Fq
    rw [if_neg (by simp [isMv]), mul_one, show tq (.inr ([(x, a₁, a₂)], some s, decide (s ≠ 0)) : Ac d) = 1 from if_neg (by simp [isMv]), mul_one]
    show (if s ≠ 0 then g else 1) = g ^ s.natAbs
    by_cases h0 : s = 0
    · simp [h0]
    · have : s.natAbs = 1 := by have := abs_le.1 hs'; omega
      rw [if_pos h0, this, pow_one]
  | ps x j => cases h
  | ed c nm hd => cases h

theorem wt_leQ {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {Q : Box} (hl : Q.len < J) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) (hd : 2 ≤ d)
    {G : Finset (MkB d J)} (bG : BalB G) (dG : ∀ z ∈ G, 0 < dep Q z.cell) {e : ExB d J} (hR : Rok Q e) (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i)) (hc : Can J (glu Q G e c t)) (hK : Kin Q J e.1 e.2.1 (glu Q G e c t)) (K : ℕ)
    (hKi : K = (open Classical in (Finset.univ.filter fun i => isMv ((glu Q G e c t).1.2.2 i) = true ∧ inA Q J ((glu Q G e c t).2 i, (glu Q G e c t).1.2.2 i)).card)) :
    Din P g Q J (glu Q G e c t) * er (wQ Q J (glu Q G e c t) * Real.exp K) ≤
      er (g ^ (netCount Q (rcB Q e)).natAbs * ((10 * P.τ) ^ c.1.1 * Real.exp ((2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len)))) := by
  classical
  set ω := glu Q G e c t with hω
  have pm := acs_glu Q G e c t
  let f : ℝ × Ac d → ℝ := fun a => if inA Q J a then Fq P g a.2 else 1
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
      calc _ ≤ ∏ i : Fin c.1.1, 10 * P.τ * g ^ (dnA (Sum.inl (c.1.2.2 i) : Ac d)).natAbs := Finset.prod_le_prod (fun i _ => by show 0 ≤ f _; rw [show f (t i, _) = _ from if_pos (inI i)]; exact (Fq_free hτ g0 _).1)
            fun i _ => by show f _ ≤ _; rw [show f (t i, _) = _ from if_pos (inI i)]; exact (Fq_free hτ g0 _).2
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    have p0 : 0 ≤ ∏ i, (f ∘ fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) i := Finset.prod_nonneg fun i _ => by show 0 ≤ f _; rw [show f (t i, _) = _ from if_pos (inI i)]; exact (Fq_free hτ g0 _).1
    have p2 : ∏ z ∈ G, z.act.elim 1 f = g ^ ∑ z ∈ G, z.src.natAbs := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun z hz => ?_
      cases ha : z.act with
      | none =>
        cases z with
        | un x u a₁ a₂ s => cases ha
        | ps x j => simp [MkB.src]
        | ed c nm hd => simp [MkB.src]
      | some a => exact (if_pos (inG z hz a ha)).trans (Fq_mark P g0 g1 ha (bG.src z hz))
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
  have split : ((∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * Real.exp (P.τ * P.μ * oc)) * (wQ Q J ω * Real.exp K) =
      (∏ i, f (ω.2 i, ω.1.2.2 i)) * Real.exp (P.τ * P.μ * oc + (((bs Q d).card : ℝ) * Q.len)) := by
    have k1 : Real.exp K = ∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then (if isMv (ω.1.2.2 i) = true then Real.exp 1 else 1) else 1 := by
      rw [show (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then (if isMv (ω.1.2.2 i) = true then Real.exp 1 else 1) else 1) = ∏ i, if isMv (ω.1.2.2 i) = true ∧ inA Q J (ω.2 i, ω.1.2.2 i) then Real.exp 1 else 1 from
        Finset.prod_congr rfl fun i _ => by by_cases a : inA Q J (ω.2 i, ω.1.2.2 i) <;> by_cases b : isMv (ω.1.2.2 i) = true <;> simp [a, b]]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hKi, ← Real.exp_nat_mul, mul_one]
    have k2 : wQ Q J ω = (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then tq (ω.1.2.2 i) else 1) * Real.exp (((bs Q d).card : ℝ) * Q.len) := by
      unfold wQ; congr!
    have k3 : ∏ i, f (ω.2 i, ω.1.2.2 i) = (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then tq (ω.1.2.2 i) else 1) *
        ∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then (if isMv (ω.1.2.2 i) = true then Real.exp 1 else 1) else 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [f, Fq]; split_ifs <;> simp
    rw [k3, ← k1, k2, Real.exp_add]; ring
  have ex : P.τ * P.μ * oc + (((bs Q d).card : ℝ) * Q.len) ≤ (2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len) := by
    rw [← vol]
    have o1' : oc ≤ 2 * Q.vol := by rw [vol]; linarith
    have a1 : P.τ * P.μ * oc ≤ P.τ * |P.μ| * (2 * Q.vol) := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) hτ) o1' o0 (by positivity)
    have a2 : (((bs Q d).card : ℝ) * Q.len) ≤ Q.vol := vol.ge
    have := mul_nonneg (abs_nonneg P.ν) V0
    nlinarith
  unfold Din
  rw [← hoc, ← ENNReal.ofReal_mul (mul_nonneg A0 (Real.exp_pos _).le), split]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((10 * P.τ) ^ c.1.1 * g ^ (netCount Q (rcB Q e)).natAbs) * Real.exp ((2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len)) :=
        mul_le_mul prod (Real.exp_le_exp.2 ex) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring
theorem crude_ptQ {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (Q : CbB d J) {G : Finset (MkB d J)} (bG : BalB G) (dG : ∀ z ∈ G, 0 < dep Q.1 z.cell) (e : ExB d J)
    (h0 : g = 0 → netCount Q.1 (rcB Q.1 e) = 0) :
    gPow g (netCount Q.1 (rcB Q.1 e)) * ∫⁻ ω : HB d J, er (wQ Q.1 J ω.1 * Real.exp (Kio Q.1 J ω.1)) ∂kerC P g Q.1 G e ≤ er (Real.exp (cC2 P * Q.1.s ^ 3)) := by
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
  let H : Hs d → ℝ≥0∞ := fun ω => er (wQ Q J ω * Real.exp (Kio Q J ω))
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
        exact wt_leQ hτ g0 g1 hl h1 h2 hd bG dG hR c ht.2 hω.1 hω.2 _ rfl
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
end FH.W14.Crude
#print axioms FH.W14.Crude.crude_ptQ
