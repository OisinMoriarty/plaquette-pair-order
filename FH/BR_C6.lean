/-
FH.BR_C6: **Lemma C.6 (l. 1117), PROVED** as encoded in `C_6`, on the actual new family, from `Geo` and `Base`. 
-/
import FH.C_Cite
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.C Classical

theorem dist_le_diam {M : PM} {X : Finset M.Cell} {x y : M.Cell} (hx : x ∈ X) (hy : y ∈ X) : M.dist x y ≤ M.diam X := by
  refine le_csSup ?_ (.inr ⟨x, hx, y, hy, rfl⟩)
  refine ⟨∑ x : M.Cell, ∑ y : M.Cell, |M.dist x y|, ?_⟩
  rintro a (rfl | ⟨x, _, y, _, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun y => |M.dist x y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y : M.Cell, |M.dist x y|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)))
theorem diam_nonneg {M : PM} (X : Finset M.Cell) : 0 ≤ M.diam X := by
  refine le_csSup ?_ (.inl rfl)
  refine ⟨∑ x : M.Cell, ∑ y : M.Cell, |M.dist x y|, ?_⟩
  rintro a (rfl | ⟨x, _, y, _, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun y => |M.dist x y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y : M.Cell, |M.dist x y|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)))
theorem diam_le' {M : PM} {X : Finset M.Cell} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ X, ∀ y ∈ X, M.dist x y ≤ b) : M.diam X ≤ b :=
  csSup_le ⟨0, .inl rfl⟩ (by rintro a (rfl | ⟨x, hx, y, hy, rfl⟩); exacts [hb, h x hx y hy])

/-- **Diameters add along a connected union.** -/
theorem diam_union {M : PM} (tri : ∀ x y z, M.dist x z ≤ M.dist x y + M.dist y z) (sy : ∀ x y, M.dist x y = M.dist y x) {n : ℕ} (S : Fin n → Finset M.Cell)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (S a) (S b)) i j) : M.diam (Finset.univ.biUnion S) ≤ ∑ i, M.diam (S i) := by
  have nn : ∀ I : Finset (Fin n), 0 ≤ ∑ i ∈ I, M.diam (S i) := fun I => Finset.sum_nonneg fun i _ => diam_nonneg _
  refine diam_le' (nn _) fun x hx y hy => ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.1 hy
  let Pr : Finset (Fin n) → Prop := fun I => ∀ i ∈ I, ∀ k ∈ I, ∀ x ∈ S i, ∀ y ∈ S k, M.dist x y ≤ ∑ i ∈ I, M.diam (S i)
  let 𝓕 : Finset (Finset (Fin n)) := Finset.univ.filter fun I => a ∈ I ∧ Pr I
  have h0 : ({a} : Finset (Fin n)) ∈ 𝓕 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, fun i hi k hk x hx y hy => by
    rw [Finset.mem_singleton] at hi hk; subst hi; subst hk; rw [Finset.sum_singleton]; exact dist_le_diam hx hy⟩
  obtain ⟨I, hI, hmax⟩ := 𝓕.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨_, haI, hP⟩ := Finset.mem_filter.1 hI
  have step : ∀ i ∈ I, ∀ l, ¬ Disjoint (S i) (S l) → l ∈ I := by
    intro i hi l hl
    by_contra hlI
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.1 hl
    have : insert l I ∈ 𝓕 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_of_mem haI, ?_⟩
      intro p hp q hq x hx y hy
      rw [Finset.sum_insert hlI]
      have dl := diam_nonneg (S l)
      rcases Finset.mem_insert.1 hp with rfl | hp' <;> rcases Finset.mem_insert.1 hq with rfl | hq'
      · linarith [dist_le_diam hx hy, nn I]
      · linarith [tri x z y, dist_le_diam hx hz2, hP i hi q hq' z hz1 y hy]
      · linarith [tri x z y, dist_le_diam hz2 hy, hP p hp' i hi x hx z hz1]
      · linarith [hP p hp' q hq' x hx y hy]
    have := hmax _ this
    rw [Finset.card_insert_of_notMem hlI] at this; omega
  have hbI' : ∀ b, Relation.ReflTransGen (fun a b => ¬ Disjoint (S a) (S b)) a b → b ∈ I := by
    intro b h
    induction h with
    | refl => exact haI
    | tail _ h ih => exact step _ ih _ h
  have hbI := hbI' b (hc a b)
  exact (hP a haI b hbI x ha y hb).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => diam_nonneg _)

theorem C_6_holds : C_6 := by
  intro c hc
  refine ⟨max 1 c.r₀, ?_⟩
  intro R₀ hR₀ M g agree C₅ hM j U F ε' hper hok h10
  set R := c.Rj R₀ j with hRdef
  set W : ℕ := 2 ^ j
  have hϱ : (134 * 200 : ℝ) ≤ c.ϱ := hc.r.1
  have ϱ1 : 1 ≤ c.ϱ := by linarith
  have hR0 : 1 ≤ R₀ := (le_max_left _ _).trans hR₀
  have hRR : R₀ ≤ R := le_mul_of_one_le_right (by linarith) (one_le_pow₀ ϱ1)
  have hR : 1 ≤ R := hR0.trans hRR
  have hr : c.r₀ ≤ R := (le_max_right _ _).trans (hR₀.trans hRR)
  have R0 : 0 < R := by linarith
  have hR' : c.Rj R₀ (j + 1) = c.ϱ * R := by simp only [hRdef, Cst.Rj, pow_succ]; ring
  have hW : (1 : ℝ) ≤ ((W : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have W0 : (0 : ℝ) < W := by linarith
  have hWp : ((2 : ℝ) ^ j) = (W : ℝ) := by simp [W]
  have hWp' : ((2 : ℝ) ^ (j + 1)) = 2 * (W : ℝ) := by rw [pow_succ, hWp]; ring
  have hCv : 1 ≤ c.Cv := hc.v
  have hG : GeoConst c.Cv c.ϱ c.K := ⟨hCv, hc.K1, hϱ, hc.r.2.1, hc.r.2.2.2⟩
  have hb := hM.base
  -- old labels
  have old : ∀ a, (W : ℝ) ≤ (F.lab a).m ∧ M.diam (F.lab a).S ≤ 1 / 200 * R * ((F.lab a).m / W) ∧ ((F.lab a).S.card : ℝ) ≤ R ^ 3 * ((F.lab a).m / W) ∧
      (F.lab a).fsum ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * ((F.lab a).m / W) ∧ ∀ i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ R / c.ϱ := by
    intro a
    obtain ⟨h1, h2, h3, h4, h5⟩ := h10 a
    rw [hWp] at h2 h3 h4
    exact ⟨by exact_mod_cast h1, h2, h3, h4, h5⟩
  have hball : ∀ a : M.Pt, M.diam (M.B a (32 * R)) ≤ 67 * R ∧ ((M.B a (32 * R)).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 := by
    intro a
    refine ⟨(hb.ball a (32 * R) (by positivity)).trans (by linarith), (hM.geo.ball_card a (32 * R) (by linarith)).trans ?_⟩
    have : 0 ≤ c.Cv * R ^ 3 := by positivity
    nlinarith
  have q1 : ∀ m : ℝ, (W : ℝ) ≤ m → 1 ≤ m / W := fun m h => by rwa [le_div_iff₀ W0, one_mul]
  -- enlarged footprints
  have tilde : ∀ a, M.diam (tS R W (F.lab a)) ≤ 67 * R * ((F.lab a).m / W) ∧ ((tS R W (F.lab a)).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * ((F.lab a).m / W) := by
    intro a
    obtain ⟨o1, o2, o3, _, _⟩ := old a
    have q := q1 _ o1
    unfold tS; split
    · obtain ⟨b1, b2⟩ := hball (F.lab a).anchor
      exact ⟨b1.trans (le_mul_of_one_le_right (by positivity) q), b2.trans (le_mul_of_one_le_right (by positivity) q)⟩
    · refine ⟨o2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)), o3.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))⟩
      have : 0 < R ^ 3 := by positivity
      nlinarith
  -- from numbers to (C10) at `j+1`
  have fin : ∀ (L : Label M g) (m₀ : ℝ), 0 ≤ m₀ → m₀ ≤ L.m → 2 * W ≤ L.m → M.diam L.S ≤ 67 * R * m₀ / W → (L.S.card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * m₀ / W →
      L.fsum ≤ 1 / 8 * (c.ϱ * R) ^ (3 / 2 : ℝ) * (L.m / (2 * W)) → (∀ i, c.r₀ ≤ L.r i ∧ L.r i ≤ R) → C10 c R₀ (j + 1) L := by
    intro L m₀ h0 h1 h2 h3 h4 h5 h6
    have hs := C_6_step hG hR hW h0 h1 h3 h4 (F := 0) (by positivity)
    unfold C10; rw [hR', hWp']
    refine ⟨by rw [pow_succ, mul_comm]; exact h2, hs.1, hs.2.1, h5, fun i => ⟨(h6 i).1, ?_⟩⟩
    rw [mul_comm, mul_div_assoc, div_self (by linarith), mul_one]; exact (h6 i).2
  have rold : ∀ a i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ R := fun a i => ⟨((old a).2.2.2.2 i).1, ((old a).2.2.2.2 i).2.trans (div_le_self R0.le ϱ1)⟩
  -- an old flag sum in the new budget
  have fold : ∀ (x m₀ m : ℝ), m₀ ≤ m → 0 ≤ m₀ → x ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * (m₀ / W) → x ≤ 1 / 8 * (c.ϱ * R) ^ (3 / 2 : ℝ) * (m / (2 * W)) := fun x m₀ m h h0 hx => by
    exact (C_6_step (D := 0) (S := 0) hG hR hW h0 h (by positivity) (by positivity) (by rw [mul_div_assoc]; exact hx)).2.2
  have hint := C_6_int U F R W j c.c₀ ε' fun a => by have := (h10 a).1; exact this
  refine ⟨?_, fun a ha => ?_⟩
  · rintro (cl | a | ⟨k, a⟩)
    · -- clusters
      obtain ⟨⟨n, p⟩, hn, hcon, hdj⟩ := cl
      have hm : ∀ i, (((p i).asLabel U F R W c.c₀).m : ℕ) = (p i).lab.m := fun i => by cases p i <;> rfl
      have pt : ∀ i, M.diam (tS R W (p i).lab) ≤ 67 * R * ((p i).lab.m / W) ∧ ((tS R W (p i).lab).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * ((p i).lab.m / W) := fun i => by
        cases h : p i with
        | inl a => exact tilde a
        | inr a => exact tilde a.1
      have em : ((∑ i, ((p i).asLabel U F R W c.c₀).m : ℕ) : ℝ) = ∑ i, ((p i).lab.m : ℝ) := by push_cast; exact Finset.sum_congr rfl fun i _ => by rw [hm]
      have m0 : 0 ≤ ∑ i, ((p i).lab.m : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      refine fin _ (∑ i, ((p i).lab.m : ℝ)) m0 em.ge (hint (.inl ⟨⟨n, p⟩, hn, hcon, hdj⟩)) ?_ ?_ ?_ ?_
      · refine (diam_union hb.tri hb.symm (fun i => tS R W (p i).lab) hcon).trans ((Finset.sum_le_sum fun i _ => (pt i).1).trans (le_of_eq ?_))
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      · refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
        push_cast
        refine (Finset.sum_le_sum fun i _ => (pt i).2).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      · refine fold _ (∑ i, ((p i).lab.m : ℝ)) _ em.ge m0 ?_
        have e : (cluster U F R W c.c₀ ⟨⟨n, p⟩, hn, hcon, hdj⟩).fsum = ∑ i, ((p i).asLabel U F R W c.c₀).fsum := by
          unfold Label.fsum cluster; exact Fintype.sum_sigma _
        show (cluster U F R W c.c₀ ⟨⟨n, p⟩, hn, hcon, hdj⟩).fsum ≤ _
        rw [e, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        cases h : p i with
        | inl a => exact (old a).2.2.2.1
        | inr a =>
          show ∑ i : Empty, _ ≤ _
          rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
      · rintro ⟨i, f⟩
        have : ∀ (q : Particle F W) (f : (q.asLabel U F R W c.c₀).nF), c.r₀ ≤ (q.asLabel U F R W c.c₀).r f ∧ (q.asLabel U F R W c.c₀).r f ≤ R := by
          rintro (a | a) f
          · exact rold a f
          · exact f.elim
        exact this (p i) f
    · -- ineligible singletons
      obtain ⟨o1, o2, o3, o4, _⟩ := old a.1
      have q := q1 _ o1
      have R3 : 0 < R ^ 3 := by positivity
      refine fin (F.lab a.1) (F.lab a.1).m (Nat.cast_nonneg _) le_rfl (not_lt.1 a.2) ?_ ?_ (fold _ _ _ le_rfl (Nat.cast_nonneg _) o4) (rold a.1)
      · rw [mul_div_assoc]; exact o2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      · rw [mul_div_assoc]; exact o3.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
    · -- eligible singletons: kinds 3, 4, 5
      have o := old a.1
      obtain ⟨o1, o2, o3, o4, _⟩ := o
      have q := q1 _ o1
      obtain ⟨b1, b2⟩ := hball (F.lab a.1).anchor
      have m0 : (0 : ℝ) ≤ (F.lab a.1).m := Nat.cast_nonneg _
      have hi := hint (.inr (.inr (k, a)))
      have dS : M.diam (M.B (F.lab a.1).anchor (32 * R)) ≤ 67 * R * (F.lab a.1).m / W := by
        rw [mul_div_assoc]; exact b1.trans (le_mul_of_one_le_right (by positivity) q)
      have cS : ((M.B (F.lab a.1).anchor (32 * R)).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * (F.lab a.1).m / W := by
        rw [mul_div_assoc]; exact b2.trans (le_mul_of_one_le_right (by positivity) q)
      have mle : ((F.lab a.1).m : ℝ) ≤ (((F.lab a.1).m + W : ℕ) : ℝ) := by push_cast; linarith
      have m2 : 2 * W ≤ (F.lab a.1).m + W := by have : W ≤ (F.lab a.1).m := by exact_mod_cast o1
                                                omega
      show C10 c R₀ (j + 1) (if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c.c₀ ε' (F.lab a.1))
      split
      · refine fin (failed R W (F.lab a.1)) _ m0 mle m2 dS cS ?_ (fun _ => ⟨hr, le_rfl⟩)
        have hf : (failed R W (F.lab a.1)).fsum = R ^ (3 / 2 : ℝ) := by show ∑ _i : Unit, R ^ (3 / 2 : ℝ) = _; simp
        rw [hf]
        refine C_6_failed hϱ hR ?_
        rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast m2
      · split
        · exact fin (trueRes U F R W j ε' (F.lab a.1)) _ m0 mle m2 dS cS (fold _ _ _ mle m0 o4) (rold a.1)
        · refine fin (dumRes U F R W j c.c₀ ε' (F.lab a.1)) _ m0 mle m2 dS cS ?_ (fun i => i.elim)
          show ∑ i : Empty, _ ≤ _
          rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · obtain ⟨o1, o2, o3, o4, o5⟩ := old a
    have hm : ((F.lab a).m : ℝ) < 2 * W := by exact_mod_cast ha
    have he := C_6_eligible (by linarith [hc.K1] : 0 < c.K) R0 W0 hc.r.2.1 hm o2 o4
    exact ⟨he.1.trans (by linarith), fun i => (o5 i).2.trans he.2.1⟩

#print axioms C_6_holds
end FH.BR
