/-
FH.HX_WP: **Lemma D.18** (`D_18v`), with the constant `C = 1`: the free pins at the given sites in the slots are taken out of the sum over histories (shuffle identity), the potential changes by at most `ε₀` per pin.
No axioms, no `sorry`.
-/
import FH.HX_WO
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX.Sh
open FH
theorem lower_of {x : ℝ} {Z : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp x) ≤ Z) : lower x Z := by
  unfold lower logZ
  have hp := Real.exp_pos x
  split_ifs with h0 h1
  · rw [h0] at h; exact absurd (ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 h)) (not_le.2 hp)
  · exact le_top
  · have h2 : Real.exp x ≤ Z.toReal := (ENNReal.ofReal_le_iff_le_toReal h1).1 h
    exact_mod_cast (Real.le_log_iff_exp_le (hp.trans_le h2)).2 h2
theorem of_lower {x : ℝ} {Z : ℝ≥0∞} (h : lower x Z) : ENNReal.ofReal (Real.exp x) ≤ Z := by
  unfold lower logZ at h
  split_ifs at h with h0 h1
  · exact absurd h (by simp)
  · rw [h1]; exact le_top
  · have h2 : x ≤ Real.log Z.toReal := by exact_mod_cast h
    exact (ENNReal.ofReal_le_iff_le_toReal h1).2 ((Real.le_log_iff_exp_le (ENNReal.toReal_pos h0 h1)).1 h2)
section cmp
variable {N : ℕ} (u : Fin N → Unit1) (t : Fin N → ℝ)
def pinE (i : Fin N) : FreeEvent := .pin (u i).x (u i).a (u i).a'
def pT (i : Fin N) : Timed := ⟨t i, [u i], true⟩
open Classical in
/-- the free pins become prescribed actions -/
def uf (a : Timed) : Timed := if ∃ i, a = pT u t i then ⟨a.t, a.us, false⟩ else a
theorem uf_t (a) : (uf u t a).t = a.t := by unfold uf; split_ifs <;> rfl
theorem uf_us (a) : (uf u t a).us = a.us := by unfold uf; split_ifs <;> rfl
theorem uf_pin (i) : uf u t (pT u t i) = ⟨t i, [u i], false⟩ := by unfold uf; rw [if_pos ⟨i, rfl⟩]; rfl
theorem uf_id {a : Timed} (h : ∀ i, a ≠ pT u t i) : uf u t a = a := by unfold uf; rw [if_neg fun ⟨i, hi⟩ => h i hi]
theorem agree {X : Finset Cell} {w : Word} {l : List Timed} (h : ∀ i, ∀ z ∈ X, z.1 = (u i).x → t i ∉ cellTime z.2) : AgreeOn X ⟨w, l.map (uf u t)⟩ ⟨w, l⟩ := by
  classical
  intro z hz
  refine ⟨fun s _ => by rw [wordAt_map (uf_t u t) (uf_us u t)], ?_⟩
  dsimp only
  rw [List.filter_map, List.map_map]
  have : ((fun a : Timed => decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)) ∘ uf u t) = fun a : Timed => decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) := by
    funext a; simp only [Function.comp, uf_t, uf_us]
  rw [this]
  refine List.map_congr_left fun a ha => ?_
  have h2 := (List.mem_filter.1 ha).2
  simp only [decide_eq_true_eq] at h2
  rw [Function.comp, uf_id]
  rintro i rfl
  obtain ⟨h3, v, hv, h4⟩ := h2
  rw [show v = u i by simpa [pT] using hv] at h4
  exact h i z hz h4.symm h3
theorem hst_map {Q : Box} {lam : Record} {e : Ext} (he : e.fits Q lam) (hu : ∀ i, (u i).x ∈ Q.sites) (ht : ∀ i, Q.t0 < t i ∧ t i < Q.t1) (w : Word) (l : List Timed) :
    ∃ w' l', hst e ⟨w, l⟩ = ⟨w', l'⟩ ∧ hst e ⟨w, l.map (uf u t)⟩ = ⟨w', l'.map (uf u t)⟩ ∧ ∀ a ∈ l, a ∈ l' := by
  cases e with
  | open_ => exact ⟨w, l, rfl, rfl, fun _ h => h⟩
  | cond y =>
    refine ⟨y.w, chron (y.acts ++ l), rfl, ?_, fun a h => (R4.chron_perm _).mem_iff.2 (List.mem_append_right _ h)⟩
    show History.mk y.w (chron (y.acts ++ l.map (uf u t))) = _
    rw [← chron_map (uf_t u t), List.map_append]
    congr 3
    symm; rw [List.map_congr_left (g := id) fun a ha => ?_, List.map_id]
    refine uf_id u t ?_
    rintro i rfl
    exact he.out _ ha (u i) (by simp [pT]) ⟨hu i, ht i⟩
theorem phi_diff {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (hε : 0 ≤ P.ε₀) {Q : Box} {lam : Record} {e : Ext} (he : e.fits Q lam) (hu : ∀ i, (u i).x ∈ Q.sites) (ht : ∀ i, Q.t0 < t i ∧ t i < Q.t1) (w : Word) (l : List Timed)
    (hl : ∀ i, pT u t i ∈ l) : PhiOn Φ Q e ⟨w, l.map (uf u t)⟩ - N * P.ε₀ ≤ PhiOn Φ Q e ⟨w, l⟩ := by
  classical
  obtain ⟨w', l', e1, e2, e3⟩ := hst_map u t he hu ht w l
  have s1 := sel_summable hΦ Q e (hst e ⟨w, l.map (uf u t)⟩)
  have s2 := sel_summable hΦ Q e (hst e ⟨w, l⟩)
  rw [PhiOn_eq, PhiOn_eq]
  obtain ⟨β, h1, h2⟩ := hΦ.norm
  have h0 : ∀ X, 0 ≤ β X := beta_nn (P := P) h1
  let T : Finset Cell := Finset.univ.image fun i => ((u i).x, ⌊t i⌋)
  have hT : (T.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_image_le.trans (by simp))
  obtain ⟨s3, s4⟩ := supp_sum h0 h2 T
  have key : ∀ X, (if sel Q e X then Φ X (hst e ⟨w, l.map (uf u t)⟩) else 0) ≤ (if sel Q e X then Φ X (hst e ⟨w, l⟩) else 0) + if ∃ z ∈ T, z ∈ X then β X else 0 := fun X => by
    have nn : 0 ≤ (if ∃ z ∈ T, z ∈ X then β X else 0) := by split_ifs; exacts [h0 X, le_rfl]
    by_cases hs : sel Q e X
    · rw [if_pos hs, if_pos hs, e1, e2]
      by_cases hX : ∃ z ∈ T, z ∈ X
      · rw [if_pos hX]
        obtain ⟨z, hz, hzX⟩ := hX
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        rw [hΦ.nopin X ⟨w', l'⟩ ⟨_, e3 _ (hl i), rfl, u i, by simp [pT], _, hzX, rfl, Int.floor_le _, Int.lt_floor_add_one _⟩, zero_add]
        exact (le_abs_self _).trans (h1 _ _)
      · rw [hΦ.reads X _ _ (agree u t (w := w') (l := l') fun i z hz e h => hX ⟨z, Finset.mem_image.2 ⟨i, Finset.mem_univ _, Prod.ext e.symm (Int.floor_eq_iff.2 ⟨h.1, h.2⟩)⟩, hz⟩)]
        linarith
    · rw [if_neg hs, if_neg hs]; linarith
  have := s1.tsum_le_tsum key (s2.add s3)
  rw [s2.tsum_add s3] at this
  have : (T.card : ℝ) * P.ε₀ ≤ N * P.ε₀ := mul_le_mul_of_nonneg_right hT hε
  linarith
theorem ms_all {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {p : FreeEvent → Prop} : (∀ i, p (ev i)) ↔ ∀ x ∈ ms ts ev, p x.2 := by
  unfold ms; simp
theorem ms_prod {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (φ : FreeEvent → ℝ) : ∏ i, φ (ev i) = ((ms ts ev).map fun x => φ x.2).prod := by
  unfold ms; rw [Multiset.map_map]; rfl
def tmE (x : ℝ × FreeEvent) : Timed := ⟨x.1, x.2.units, x.2.isPin⟩
/-- pointwise comparison -/
theorem wcmp {S : State} (hΦ : PotOk S.P S.Φ) (hε : 0 ≤ S.P.ε₀) {Q : Box} {lam : Record} {e : Ext} (he : e.fits Q lam) (hu : ∀ i, (u i).x ∈ Q.sites) (hp : ∀ i, pinMove (u i).a (u i).a' = true)
    (ht : ∀ i, Q.t0 < t i ∧ t i < Q.t1) (f : Fin N → Face) {g : ℝ} (hg : 0 ≤ g) {l : ℕ} (r : Fin l → ℝ) (e2 : Fin l → FreeEvent) (h2 : ∀ i, ¬ (e2 i).isPin = true) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (hts : StrictMono ts)
    (hm : ms ts ev = ms t (pinE u) + ms r e2) :
    ENNReal.ofReal ((Real.sqrt 2 * g * S.P.τ) ^ N * Real.exp (-(N * S.P.ε₀))) * weight S.P 0 0 (PhiOn S.Φ Q e) Q lam.wlo lam.whi (addPins lam u f t).timed r e2 ≤ weight S.P g 0 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed ts ev := by
  classical
  have hτ := S.P.hτ
  have hc : 0 ≤ (Real.sqrt 2 * g * S.P.τ) ^ N * Real.exp (-(N * S.P.ε₀)) := by positivity
  -- the two lists
  have hL1 : (List.ofFn fun i => (⟨ts i, (ev i).units, (ev i).isPin⟩ : Timed)).Perm ((List.ofFn fun i => pT u t i) ++ List.ofFn fun i => (⟨r i, (e2 i).units, (e2 i).isPin⟩ : Timed)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
    have := congrArg (Multiset.map tmE) hm
    rw [Multiset.map_add, ms_list, ms_list, ms_list, Multiset.map_coe, Multiset.map_coe, Multiset.map_coe, List.map_ofFn, List.map_ofFn, List.map_ofFn] at this
    exact this
  have hd : (List.ofFn fun i => (⟨ts i, (ev i).units, (ev i).isPin⟩ : Timed)).Pairwise fun a b => a.t ≠ b.t := List.pairwise_ofFn.2 fun i j hij => (hts hij).ne
  have eL : allActs (addPins lam u f t).timed r e2 = (allActs lam.timed ts ev).map (uf u t) := by
    unfold allActs
    rw [← chron_map (uf_t u t)]
    refine chron_fib fun s => ?_
    have a1 : lam.timed.map (uf u t) = lam.timed := by
      rw [List.map_congr_left (g := id) fun a ha => ?_, List.map_id]
      refine uf_id u t ?_
      rintro i rfl
      obtain ⟨b, -, hb⟩ := List.mem_map.1 ha
      exact absurd (congrArg Timed.pin hb) (by simp [pT])
    have a2 : (List.ofFn fun i => (⟨r i, (e2 i).units, (e2 i).isPin⟩ : Timed)).map (uf u t) = List.ofFn fun i => (⟨r i, (e2 i).units, (e2 i).isPin⟩ : Timed) := by
      rw [List.map_congr_left (g := id) fun a ha => ?_, List.map_id]
      refine uf_id u t ?_
      rintro i rfl
      obtain ⟨b, hb⟩ := (List.mem_ofFn' _ _).1 ha
      exact h2 b (congrArg Timed.pin hb)
    have a3 : (List.ofFn fun i => pT u t i).map (uf u t) = List.ofFn fun i => (⟨t i, [u i], false⟩ : Timed) := by
      rw [List.map_ofFn]; congr 1; funext i; exact uf_pin u t i
    have a4 : (addPins lam u f t).timed = lam.timed ++ List.ofFn fun i => (⟨t i, [u i], false⟩ : Timed) := by
      unfold Record.timed addPins; rw [List.map_append, List.map_ofFn]; rfl
    have a5 := fib_perm (hL1.map (uf u t)) (List.pairwise_map.2 (hd.imp fun h => by rwa [uf_t, uf_t])) s
    rw [List.map_append, a2, a3] at a5
    rw [List.map_append, a1, a4, fib_append s lam.timed (List.map _ _), a5, fib_append, fib_append, fib_append, List.append_assoc]
  have hmem : ∀ i, pT u t i ∈ allActs lam.timed ts ev := fun i => (R4.chron_perm _).mem_iff.2 (List.mem_append_right _ (hL1.mem_iff.2 (List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))))
  have hφ := phi_diff u t hΦ hε he hu ht lam.wlo (allActs lam.timed ts ev) hmem
  have hocc : occupation Q lam.wlo ((allActs lam.timed ts ev).map (uf u t)) = occupation Q lam.wlo (allActs lam.timed ts ev) := by
    unfold occupation; simp only [wordAt_map (uf_t u t) (uf_us u t)]
  have hprod : ∏ i, amplitude S.P g (ev i) = (Real.sqrt 2 * g * S.P.τ) ^ N * ∏ i, amplitude S.P 0 (e2 i) := by
    rw [ms_prod ts, hm, Multiset.map_add, Multiset.prod_add, ← ms_prod, ← ms_prod]
    congr 1
    · simp [pinE, amplitude]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have := h2 i
      cases h : e2 i with
      | move => rfl
      | pin => rw [h] at this; exact absurd rfl this
  have hpn : 0 ≤ ∏ i, amplitude S.P 0 (e2 i) := Finset.prod_nonneg fun i _ => by
    cases e2 i <;> simp only [amplitude] <;> positivity
  unfold weight
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [eL, run_map (uf_us u t), hocc]
  by_cases hc2 : (∀ i, (e2 i).ok Q.sites) ∧ ∃ v, run (allActs lam.timed ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x
  · have hc1 : (∀ i, (ev i).ok Q.sites) ∧ ∃ v, run (allActs lam.timed ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x := by
      refine ⟨(ms_all (ts := ts)).2 ?_, hc2.2⟩
      rw [hm]; intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact (ms_all (ts := t) (ev := pinE u)).1 (fun i => ⟨hu i, hp i⟩) x hx
      · exact (ms_all (ts := r)).1 hc2.1 x hx
    rw [if_pos hc1]
    refine (mul_le_mul_left' (le_of_eq (if_pos hc2)) _).trans ?_
    rw [← ENNReal.ofReal_mul hc, hprod]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = (Real.sqrt 2 * g * S.P.τ) ^ N * (∏ i, amplitude S.P 0 (e2 i)) * Real.exp (S.P.τ * S.P.μ * occupation Q lam.wlo (allActs lam.timed ts ev) + (PhiOn S.Φ Q e ⟨lam.wlo, (allActs lam.timed ts ev).map (uf u t)⟩ - N * S.P.ε₀)) := by
          rw [show S.P.τ * S.P.μ * occupation Q lam.wlo (allActs lam.timed ts ev) + (PhiOn S.Φ Q e ⟨lam.wlo, (allActs lam.timed ts ev).map (uf u t)⟩ - N * S.P.ε₀) = -(N * S.P.ε₀) + (S.P.τ * S.P.μ * occupation Q lam.wlo (allActs lam.timed ts ev) + PhiOn S.Φ Q e ⟨lam.wlo, (allActs lam.timed ts ev).map (uf u t)⟩) by ring, Real.exp_add (-(N * S.P.ε₀))]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  · exact (mul_le_mul_left' (le_of_eq (if_neg hc2)) _).trans (by simp)
end cmp
theorem ne_ae {l : ℕ} (j : Fin l) (c : ℝ) : ∀ᵐ r : Fin l → ℝ, r j ≠ c := by
  have : (volume : Measure (Fin l → ℝ)) {r | r j = c} = 0 := by rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin l => (volume : Measure ℝ)) j c
  rw [ae_iff]; simpa using this
instance : Countable FreeEvent := by
  haveI : Countable Letter := Countable.of_equiv (Fin 4) ⟨fun i => ![.e, .d, .c, .s] i, fun | .e => 0 | .d => 1 | .c => 2 | .s => 3, by decide, by rintro (_ | _ | _ | _) <;> rfl⟩
  exact Function.Injective.countable (f := fun q : FreeEvent => match q with
    | .move x h a b a' b' => (Sum.inl (x, h, a, b, a', b') : (Site × Bool × Letter × Letter × Letter × Letter) ⊕ (Site × Letter × Letter))
    | .pin x a a' => Sum.inr (x, a, a')) (by rintro (_ | _) (_ | _) h <;> simp_all)
/-- without pins the kernel is a sum over moves -/
theorem kernel_nopin (P : Params) (Φ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) :
    kernel P 0 0 Φ Q w w' pres = ∑' l : ℕ, ∑' e2 : Fin l → {e : FreeEvent // ¬ e.isPin = true}, ∫⁻ r in Sx Q.t0 Q.t1 l, weight P 0 0 Φ Q w w' pres r fun i => (e2 i).1 := by
  unfold kernel
  refine tsum_congr fun l => ?_
  have inj : Function.Injective fun (e2 : Fin l → {e : FreeEvent // ¬ e.isPin = true}) i => (e2 i).1 := fun a b h => funext fun i => Subtype.ext (congrFun h i)
  rw [← inj.tsum_eq (f := fun ev => ∫⁻ ts in simplex Q l, weight P 0 0 Φ Q w w' pres ts ev) fun ev hev => ?_]
  · rfl
  · by_contra hn
    refine hev ?_
    have : ∃ i, (ev i).isPin = true := by
      by_contra h; push_neg at h; exact hn ⟨fun i => ⟨ev i, by simpa using h i⟩, rfl⟩
    obtain ⟨i, hi⟩ := this
    have a0 : amplitude P 0 (ev i) = 0 := by
      cases h : ev i with
      | move => rw [h] at hi; exact absurd hi (by simp [FreeEvent.isPin])
      | pin => simp [amplitude]
    have : ∀ ts, weight P 0 0 Φ Q w w' pres ts ev = 0 := fun ts => by
      unfold weight; simp only [Finset.prod_eq_zero (f := fun i => amplitude P 0 (ev i)) (Finset.mem_univ i) a0, zero_mul, ENNReal.ofReal_zero, ite_self]
    simp only [this, lintegral_zero]
theorem D_18v_proof (P₀ : Params) (c : DConst) : D_18v P₀ c := by
  classical
  refine ⟨1, fun S hS hM Csep Hact hH Q lam ext N u f s hs hacts he hp m hm => lower_of ?_⟩
  have hΦ := hS.pot
  have hε := hS.eps
  have hτ := S.P.hτ
  set ℓ : ℝ := Q.s ^ (-Csep) with hℓ
  have ℓp : 0 < ℓ := Real.rpow_pos_of_pos (by linarith) _
  have hg : 0 < gOf Hact := by unfold gOf; rw [if_neg hH]; exact Real.exp_pos _
  set g := gOf Hact
  set q : ℝ := Real.sqrt 2 * g * S.P.τ with hq
  have qp : 0 < q := by positivity
  have sinj : Function.Injective s := fun i j hij => by
    by_contra h; have := hp.self i j h; rw [hij, sub_self, abs_zero] at this; linarith
  obtain ⟨σ, hσ, -⟩ := sort_unique sinj
  let K : ℝ≥0∞ := ENNReal.ofReal (q ^ N * Real.exp (-(N * S.P.ε₀))) * ENNReal.ofReal (Real.exp m)
  let U : Set (Fin N → ℝ) := Set.univ.pi fun i => Set.Icc (s (σ i)) (s (σ i) + ℓ)
  have hU : U ⊆ Sx Q.t0 Q.t1 N := fun y hy => by
    have hy : ∀ i, y i ∈ Set.Icc (s (σ i)) (s (σ i) + ℓ) := fun i => hy i (Set.mem_univ i)
    refine ⟨fun i j hij => ?_, fun i => ⟨(hp.inside (σ i)).1.trans_le (hy i).1, (hy i).2.trans_lt (hp.inside (σ i)).2⟩⟩
    have h1 := hσ hij
    have h2 := hp.self (σ i) (σ j) fun h => hij.ne (σ.injective h)
    simp only [Function.comp] at h1
    rw [abs_sub_comm, abs_of_pos (by linarith)] at h2
    linarith [(hy i).2, (hy j).1]
  have volU : volume U = ENNReal.ofReal (ℓ ^ N) := by
    rw [volume_pi_pi]; simp only [Real.volume_Icc, add_sub_cancel_left]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow ℓp.le]
  have mU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  let W := fun (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) => weight S.P g 0 (PhiOn S.Φ Q ext) Q lam.wlo lam.whi lam.timed ts ev
  have key : ∀ y ∈ U, K ≤ ∑' l : ℕ, ∑' e2 : Fin l → {e : FreeEvent // ¬ e.isPin = true}, ∫⁻ r in Sx Q.t0 Q.t1 l, up W (ms y (fun i => pinE u (σ i)) + ms r fun i => (e2 i).1) := fun y hy => by
    let t : Fin N → ℝ := y ∘ σ.symm
    have hyt : t ∘ σ = y := by funext i; simp [t]
    have ht : t ∈ slotSet Csep Q s := fun i => by have := hy (σ.symm i) (Set.mem_univ _); simpa [t] using this
    have hts := (hU hy).1
    have tinj : Function.Injective t := hts.injective.comp σ.symm.injective
    have tin : ∀ i, Q.t0 < t i ∧ t i < Q.t1 := fun i => (hU hy).2 (σ.symm i)
    have h1 := of_lower (hm t ht)
    refine (mul_le_mul_left' h1 _).trans ?_
    unfold Zfree Zcirc
    rw [kernel_nopin, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e2 => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have ae : ∀ᵐ r : Fin l → ℝ, ∀ j i, r j ≠ t i := ae_all_iff.2 fun j => ae_all_iff.2 fun i => ne_ae j (t i)
    refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ l)).2 (ae.mono fun r hr hrS => ?_))
    have em : ms y (fun i => pinE u (σ i)) = ms t (pinE u) := by rw [← ms_equiv σ t (pinE u), hyt]; rfl
    rw [em]
    have nod : ((ms t (pinE u) + ms r fun i => (e2 i).1).map Prod.fst).Nodup := by
      rw [Multiset.map_add, Multiset.nodup_add]
      refine ⟨ms_nodup.2 tinj, ms_nodup.2 hrS.1.injective, ?_⟩
      rw [Multiset.disjoint_left]
      intro a h1 h2
      unfold ms at h1 h2
      rw [Multiset.map_map] at h1 h2
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h2
      exact hr j i (hj.trans hi.symm)
    obtain ⟨n, ts, ev, h3, h4⟩ := merge_ex _ _ _ _ nod
    rw [← h4, up_eq W ev h3]
    exact wcmp u t hΦ hε he.fits hp.site hp.pin tin f hg.le r _ (fun i => (e2 i).2) ts ev h3 h4
  have e0 : Zcirc S.P g 0 (PhiOn S.Φ Q ext) Q lam = ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx Q.t0 Q.t1 n, W n ts ev := rfl
  rw [e0, shuffleW W (fun n ev => weight_meas hΦ hM g Q ext _ _ _ n ev) Q.t0 Q.t1 fun e => e.isPin = true]
  refine le_trans ?_ (ENNReal.le_tsum N)
  refine le_trans ?_ (ENNReal.le_tsum fun i => ⟨pinE u (σ i), rfl⟩)
  refine le_trans ?_ (lintegral_mono_set hU)
  refine le_trans ?_ (setLIntegral_mono' mU key)
  rw [setLIntegral_const, volU]
  show _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show (N : ℝ) * Real.log (q * ℓ) - 1 * S.P.ε₀ * N + m = Real.log (q * ℓ) * N + (-(N * S.P.ε₀) + m) by ring, Real.exp_add, Real.exp_add, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast, mul_pow]
  ring
end FH.HX.Sh
#print axioms FH.HX.Sh.D_18v_proof
