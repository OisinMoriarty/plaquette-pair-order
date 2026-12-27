/-
FH.BR_B71: **Lemma B.7(1) (l. 719), PROVED** as encoded in `B_7_1`, with `C = 3`. A connected set that meets two boxes contains a cell at the boundary of one of them. 
-/
import FH.BR_Stmt
open MeasureTheory
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

/-- cells at the boundary of a box: over the ring of boundary sites, or in the first or last time layers -/
def ring (Q : Box) : Finset Site := Q.sites.filter fun x => x.1 = Q.x1 ∨ x.1 = Q.x1 + Q.L1 - 1 ∨ x.2 = Q.x2 ∨ x.2 = Q.x2 + Q.L2 - 1
def bdC (Q : Box) : Finset Cell := (ring Q ×ˢ Finset.Icc ⌊Q.t0⌋ ⌊Q.t1⌋) ∪ Q.sites ×ˢ ({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ)
/-- the cell meets the open box -/
def cm (Q : Box) (z : Cell) : Prop := z.1 ∈ Q.sites ∧ Q.t0 < z.2 + 1 ∧ (z.2 : ℝ) < Q.t1

theorem cm_iff {Q : Box} {X : Finset Cell} (h : Q.meets X) : ∃ z ∈ X, cm Q z := by
  obtain ⟨z, hz, hs, t, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨z, hz, hs, by linarith, by linarith⟩

theorem ring_card (Q : Box) : (ring Q).card ≤ 2 * (Q.L1 + Q.L2) := by
  have h : ring Q ⊆ (({Q.x1, Q.x1 + Q.L1 - 1} : Finset ℤ) ×ˢ Finset.Ico Q.x2 (Q.x2 + Q.L2)) ∪ Finset.Ico Q.x1 (Q.x1 + Q.L1) ×ˢ ({Q.x2, Q.x2 + Q.L2 - 1} : Finset ℤ) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    have h3 := Finset.mem_product.1 h1
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    have h4 := h3.1; have h5 := h3.2
    rcases h2 with h | h | h | h
    · exact .inl ⟨.inl h, h5⟩
    · exact .inl ⟨.inr h, h5⟩
    · exact .inr ⟨h4, .inl h⟩
    · exact .inr ⟨h4, .inr h⟩
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_union_le (({Q.x1, Q.x1 + Q.L1 - 1} : Finset ℤ) ×ˢ Finset.Ico Q.x2 (Q.x2 + Q.L2)) (Finset.Ico Q.x1 (Q.x1 + Q.L1) ×ˢ ({Q.x2, Q.x2 + Q.L2 - 1} : Finset ℤ))
  rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico] at h2
  have h3 : ({Q.x1, Q.x1 + Q.L1 - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have h4 : ({Q.x2, Q.x2 + Q.L2 - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have e1 : (Q.x2 + Q.L2 - Q.x2).toNat = Q.L2 := by omega
  have e2 : (Q.x1 + Q.L1 - Q.x1).toNat = Q.L1 := by omega
  rw [e1, e2] at h2
  nlinarith

theorem bdC_card {Q : Box} (h : 1 ≤ Q.len) : ((bdC Q).card : ℝ) ≤ 3 * bArea Q := by
  have h1 := Finset.card_union_le (ring Q ×ˢ Finset.Icc ⌊Q.t0⌋ ⌊Q.t1⌋) (Q.sites ×ˢ ({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ))
  rw [Finset.card_product, Finset.card_product, Int.card_Icc] at h1
  have h2 : ({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ).card ≤ 3 := Finset.card_le_three
  have h3 : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  have h4 : ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℝ) ≤ 3 * Q.len := by
    have a := Int.lt_floor_add_one Q.t0
    have b := Int.floor_le Q.t1
    have c : ⌊Q.t0⌋ ≤ ⌊Q.t1⌋ := Int.floor_le_floor (by unfold Box.t1; linarith [Q.hlen])
    have d : (((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℤ) : ℝ) = ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    rw [← Int.cast_natCast, d]; push_cast; unfold Box.t1 at b ⊢; linarith
  have h5 : ((ring Q).card : ℝ) ≤ 2 * (Q.L1 + Q.L2) := by exact_mod_cast ring_card Q
  have h6 : ((bdC Q).card : ℝ) ≤ (ring Q).card * ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat : ℝ) + Q.sites.card * (({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ).card : ℝ) := by exact_mod_cast h1
  have h7 : (({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ).card : ℝ) ≤ 3 := by exact_mod_cast h2
  have a1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have a2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have b1 := mul_le_mul h5 h4 (Nat.cast_nonneg _) (by positivity)
  have b2 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) Q.sites.card)
  rw [h3] at b2 h6
  unfold bArea
  nlinarith [mul_nonneg a1 a2]

/-- leaving the cells of `Q` by one step -/
theorem exit_bd {Q : Box} {z w : Cell} (hz : cm Q z) (hw : ¬ cm Q w) (hd : cdist z w ≤ 1) : z ∈ bdC Q := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hz2 : z.2 ∈ Finset.Icc ⌊Q.t0⌋ ⌊Q.t1⌋ := Finset.mem_Icc.2 ⟨by
      have : ⌊Q.t0⌋ < z.2 + 1 := by rw [Int.floor_lt]; push_cast; exact h2
      omega, by rw [Int.le_floor]; exact h3.le⟩
  have hd' : (z.1.1 - w.1.1).natAbs ≤ 1 ∧ (z.1.2 - w.1.2).natAbs ≤ 1 ∧ (z.2 - w.2).natAbs ≤ 1 := by
    unfold cdist at hd; simp only [max_le_iff] at hd; tauto
  by_cases hs : w.1 ∈ Q.sites
  · refine Finset.mem_union_right _ (Finset.mem_product.2 ⟨h1, ?_⟩)
    have : ¬ (Q.t0 < w.2 + 1 ∧ (w.2 : ℝ) < Q.t1) := fun h => hw ⟨hs, h.1, h.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases a : Q.t0 < w.2 + 1
    · have b : Q.t1 ≤ w.2 := not_lt.1 fun h => this ⟨a, h⟩
      have c1 : z.2 < ⌈Q.t1⌉ := Int.lt_ceil.2 h3
      have c2 : ⌈Q.t1⌉ ≤ w.2 := Int.ceil_le.2 b
      right; right; omega
    · have b : (w.2 : ℝ) + 1 ≤ Q.t0 := not_lt.1 a
      have c1 : w.2 + 1 ≤ ⌊Q.t0⌋ := by rw [Int.le_floor]; push_cast; exact b
      have := (Finset.mem_Icc.1 hz2).1
      left; omega
  · refine Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨h1, ?_⟩, hz2⟩)
    simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at h1 hs
    omega

/-- **a connected set that meets two boxes with disjoint interiors contains a boundary cell of the first or of the second** -/
theorem two_boxes {X : Finset Cell} (hX : B.Conn X) {P P' : Box} (h : P.meets X) (h' : P'.meets X)
    (hd : ∀ x t, ¬ ((x ∈ P.sites ∧ inT P t) ∧ x ∈ P'.sites ∧ inT P' t)) : ∃ z ∈ X, z ∈ bdC P := by
  obtain ⟨z, hz, cz⟩ := cm_iff h
  obtain ⟨z', hz', cz'⟩ := cm_iff h'
  by_cases hb : cm P z'
  · -- one cell meets both boxes: it is in an extreme time layer of `P`
    refine ⟨z', hz', Finset.mem_union_right _ (Finset.mem_product.2 ⟨hb.1, ?_⟩)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push_neg at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    have a1 : ⌊P.t0⌋ < z'.2 := by
      have : ⌊P.t0⌋ < z'.2 + 1 := by rw [Int.floor_lt]; push_cast; exact hb.2.1
      omega
    have a2 : z'.2 + 1 < ⌈P.t1⌉ := by have : z'.2 < ⌈P.t1⌉ := Int.lt_ceil.2 hb.2.2
                                      omega
    have b1 : P.t0 < z'.2 := by rwa [Int.floor_lt] at a1
    have b2 : (z'.2 : ℝ) + 1 < P.t1 := by rw [Int.lt_ceil] at a2; push_cast at a2; exact a2
    -- a time of the open cell inside `P'`
    let t := (max P'.t0 z'.2 + min P'.t1 (z'.2 + 1)) / 2
    have c0 : max P'.t0 (z'.2 : ℝ) < min P'.t1 (z'.2 + 1) :=
      max_lt (lt_min (by unfold Box.t1; linarith [P'.hlen]) cz'.2.1) (lt_min cz'.2.2 (by linarith))
    have c1 := le_max_left P'.t0 (z'.2 : ℝ); have c2 := le_max_right P'.t0 (z'.2 : ℝ)
    have c3 := min_le_left P'.t1 ((z'.2 : ℝ) + 1); have c4 := min_le_right P'.t1 ((z'.2 : ℝ) + 1)
    exact hd z'.1 t ⟨⟨hb.1, by simp only [t]; linarith, by simp only [t]; linarith⟩, cz'.1, by simp only [t]; linarith, by simp only [t]; linarith⟩
  · by_contra hcon
    push_neg at hcon
    have hp := hX z hz z' hz'
    have : z' ∈ X ∧ cm P z' := by
      clear hb hz' cz'
      induction hp with
      | refl => exact ⟨hz, cz⟩
      | tail _ hab ih =>
        refine ⟨hab.1, ?_⟩
        by_contra hn
        exact hcon _ ih.1 (exit_bd ih.2 hn hab.2)
    exact hb this.2

theorem B_7_1_holds : B_7_1 := by
  refine ⟨3, ?_⟩
  intro ε₀ Φ R T hΦ hT S h m hS
  obtain ⟨β, h1, h2⟩ := hΦ.norm
  have β0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (h1 X (h X) (m X))
  have e0 : 0 ≤ ε₀ := by simpa using h2 (0, 0) ∅ (by simp)
  have hdis : ∀ P ∈ T, ∀ P' ∈ T, P ≠ P' → ∀ x t, ¬ ((x ∈ P.sites ∧ inT P t) ∧ x ∈ P'.sites ∧ inT P' t) := by
    intro P hP P' hP' hne
    have sym : Symmetric fun P P' : Box => ∀ x t, ¬ ((x ∈ P.sites ∧ inT P t) ∧ x ∈ P'.sites ∧ inT P' t) := fun P P' h x t hh => h x t ⟨hh.2, hh.1⟩
    exact hT.disj.forall sym hP hP' hne
  have key : ∀ X ∈ S, |Φ X (h X) (m X)| ≤ (T.map fun P => ∑ z ∈ bdC P, if z ∈ X then β X else 0).sum := by
    intro X hX
    have nn : ∀ P, 0 ≤ ∑ z ∈ bdC P, (if z ∈ X then β X else 0) := fun P => Finset.sum_nonneg fun z _ => by split; exacts [β0 X, le_rfl]
    by_cases hc : B.Conn X
    · obtain ⟨P, hP, P', hP', hne, m1, m2⟩ := hS X hX
      obtain ⟨z, hz, hzb⟩ := two_boxes hc m1 m2 (hdis P hP P' hP' hne)
      have a1 : β X ≤ ∑ z ∈ bdC P, (if z ∈ X then β X else 0) := by
        have := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by dsimp only; split; exacts [β0 X, le_rfl]) hzb
        simpa [hz] using this
      exact (h1 X _ _).trans (a1.trans (List.single_le_sum (by intro y hy; obtain ⟨P, _, rfl⟩ := List.mem_map.1 hy; exact nn P) _ (List.mem_map_of_mem hP)))
    · rw [hΦ.conn X hc, abs_zero]
      exact List.sum_nonneg (by intro y hy; obtain ⟨P, _, rfl⟩ := List.mem_map.1 hy; exact nn P)
  have swap : ∀ l : List Box, ∑ X ∈ S, (l.map fun P => ∑ z ∈ bdC P, if z ∈ X then β X else 0).sum = (l.map fun P => ∑ X ∈ S, ∑ z ∈ bdC P, if z ∈ X then β X else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons P l ih => simp only [List.map_cons, List.sum_cons]; rw [Finset.sum_add_distrib, ih]
  have one : ∀ P ∈ T, ∑ X ∈ S, ∑ z ∈ bdC P, (if z ∈ X then β X else 0) ≤ 3 * ε₀ * bArea P := by
    intro P hP
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _z ∈ bdC P, ε₀ := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← Finset.sum_filter]
          refine le_trans (Finset.sum_le_sum fun X _ => ?_) (h2 z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.1 hX).2)
          have : (1 : ℝ) ≤ (1 + (cdiam X : ℝ)) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (cdiam X)])
          nlinarith [β0 X]
      _ = (bdC P).card * ε₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * bArea P * ε₀ := mul_le_mul_of_nonneg_right (bdC_card (hT.sub P hP).2.2.2.2.2) e0
      _ = _ := by ring
  calc _ ≤ ∑ X ∈ S, (T.map fun P => ∑ z ∈ bdC P, if z ∈ X then β X else 0).sum := Finset.sum_le_sum key
    _ = _ := swap T
    _ ≤ (T.map fun P => 3 * ε₀ * bArea P).sum := List.sum_le_sum one
    _ = _ := List.sum_map_mul_left _ _ _

#print axioms B_7_1_holds
end FH.BR
