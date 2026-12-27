/-
FH.R5_KP1: **the sum over connected lists** (proof of C.10, "Clusters", l. 1213) for an abstract finite set of particles. The text counts rooted trees (`T_h`); here the lists are first grouped by their SET of values,
`∑_n (1/n!) ∑_{range q = S} ∏ ζ(q_i) = ∏_{p∈S} (e^{ζ(p)} - 1)`, and the sets reached from a root are summed generation by generation. The hypothesis is (C20) for `e^ζ - 1` in place of `ζ`. No axioms, no `sorry`.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
set_option linter.unusedVariables false
noncomputable section
namespace FH.R5
open Classical
variable {P : Type*}
/-- all points of `S` are reached from `A` by steps in `S` -/
def Rch (adj : P → P → Prop) (A S : Finset P) : Prop := ∀ x ∈ S, ∃ a ∈ A, Relation.ReflTransGen (fun u v => v ∈ S ∧ adj u v) a x
theorem sets_le (adj : P → P → Prop) (rf : ∀ p, adj p p) {u α : P → ℝ} (u0 : ∀ p, 0 ≤ u p) (a0 : ∀ p, 0 ≤ α p) (B₀ : Finset P) (h : ∀ p, ∑ q ∈ B₀.filter (adj p), u q * Real.exp (α q) ≤ α p) :
    ∀ (n : ℕ) (A B : Finset P), A.card + B.card ≤ n → B ⊆ B₀ → ∑ S ∈ B.powerset.filter (Rch adj A), ∏ p ∈ S, u p ≤ ∏ p ∈ A, Real.exp (α p) := by
  intro n
  induction n with
  | zero =>
    intro A B hn hB
    obtain rfl : A = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (by omega)
    calc _ ≤ ∑ S ∈ (∅ : Finset P).powerset, ∏ p ∈ S, u p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Finset.prod_nonneg fun _ _ => u0 _
      _ = _ := by simp
  | succ n ih =>
    intro A B hn hB
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [Finset.prod_empty]
      calc _ ≤ ∑ S ∈ ({∅} : Finset (Finset P)), ∏ p ∈ S, u p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => Finset.prod_nonneg fun _ _ => u0 _
            rw [Finset.mem_singleton]
            refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
            obtain ⟨b, hb, -⟩ := (Finset.mem_filter.1 hS).2 x hx
            exact absurd hb (Finset.notMem_empty b)
        _ = 1 := by simp
    · set A' := A.erase a
      set N₀ := B.filter (adj a)
      set B' := B.filter fun q => ¬ adj a q
      let e : Finset P → Finset P × Finset P := fun S => (S.filter (adj a), S.filter fun q => ¬ adj a q)
      let G : Finset P × Finset P → ℝ := fun x => (∏ p ∈ x.1, u p) * ∏ p ∈ x.2, u p
      have G0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (Finset.prod_nonneg fun _ _ => u0 _) (Finset.prod_nonneg fun _ _ => u0 _)
      have inj : Set.InjOn e (B.powerset.filter (Rch adj A)) := fun S _ S' _ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [e] at h1 h2
        rw [← Finset.filter_union_filter_neg_eq (adj a) S, ← Finset.filter_union_filter_neg_eq (adj a) S', h1, h2]
      have step : ∀ S, Rch adj A S → Rch adj (A' ∪ S.filter (adj a)) (S.filter fun q => ¬ adj a q) := by
        intro S hS x hx
        obtain ⟨xS, xa⟩ := Finset.mem_filter.1 hx
        obtain ⟨b, hb, hp⟩ := hS x xS
        have key : ∀ y, Relation.ReflTransGen (fun u v => v ∈ S ∧ adj u v) b y → y = a ∨ ∃ b' ∈ A' ∪ S.filter (adj a), Relation.ReflTransGen (fun u v => v ∈ S.filter (fun q => ¬ adj a q) ∧ adj u v) b' y := by
          intro y hy
          induction hy with
          | refl =>
            by_cases h : b = a
            · exact .inl h
            · exact .inr ⟨b, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h, hb⟩), .refl⟩
          | tail _ h2 ih' =>
            rename_i y v _
            by_cases hv : adj a v
            · exact .inr ⟨v, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2.1, hv⟩), .refl⟩
            · rcases ih' with rfl | ⟨b', h3, h4⟩
              · exact absurd h2.2 hv
              · exact .inr ⟨b', h3, h4.tail ⟨Finset.mem_filter.2 ⟨h2.1, hv⟩, h2.2⟩⟩
        rcases key x hp with rfl | h
        · exact absurd (rf x) xa
        · exact h
      have cN : N₀.card + B'.card = B.card := Finset.filter_card_add_filter_neg_card_eq_card (adj a)
      have cA : A'.card + 1 = A.card := Finset.card_erase_add_one ha
      calc ∑ S ∈ B.powerset.filter (Rch adj A), ∏ p ∈ S, u p = ∑ S ∈ B.powerset.filter (Rch adj A), G (e S) := Finset.sum_congr rfl fun S _ => (Finset.prod_filter_mul_prod_filter_not S (adj a) u).symm
        _ = ∑ x ∈ (B.powerset.filter (Rch adj A)).image e, G x := (Finset.sum_image inj).symm
        _ ≤ ∑ x ∈ N₀.powerset.sigma (fun N => B'.powerset.filter (Rch adj (A' ∪ N))), G (x.1, x.2) := by
            rw [← Finset.sum_image (f := G) (g := fun x : (_ : Finset P) × Finset P => (x.1, x.2)) (fun x _ y _ h => by cases x; cases y; simp only [Prod.mk.injEq] at h; rw [h.1, h.2])]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => G0 _
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
            rw [Finset.mem_powerset] at h1
            exact Finset.mem_image.2 ⟨⟨S.filter (adj a), S.filter fun q => ¬ adj a q⟩, Finset.mem_sigma.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset_filter _ h1), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset_filter _ h1), step S h2⟩⟩, rfl⟩
        _ = ∑ N ∈ N₀.powerset, (∏ p ∈ N, u p) * ∑ S' ∈ B'.powerset.filter (Rch adj (A' ∪ N)), ∏ p ∈ S', u p := by
            rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun N _ => by rw [Finset.mul_sum]
        _ ≤ ∑ N ∈ N₀.powerset, (∏ p ∈ N, u p * Real.exp (α p)) * ∏ p ∈ A', Real.exp (α p) := by
            refine Finset.sum_le_sum fun N hN => ?_
            have hN := Finset.mem_powerset.1 hN
            have c1 := Finset.card_union_le A' N
            have c2 := Finset.card_le_card hN
            refine (mul_le_mul_of_nonneg_left (ih (A' ∪ N) B' (by omega) ((Finset.filter_subset _ _).trans hB)) (Finset.prod_nonneg fun _ _ => u0 _)).trans ?_
            rw [Finset.prod_mul_distrib, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => u0 _)
            have h1 := Finset.prod_union_inter (s₁ := A') (s₂ := N) (f := fun p => Real.exp (α p))
            have h2 : 1 ≤ ∏ p ∈ A' ∩ N, Real.exp (α p) := by rw [← Real.exp_sum]; exact Real.one_le_exp (Finset.sum_nonneg fun p _ => a0 p)
            have h3 : 0 ≤ ∏ p ∈ A' ∪ N, Real.exp (α p) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
            nlinarith
        _ = (∏ p ∈ N₀, (1 + u p * Real.exp (α p))) * ∏ p ∈ A', Real.exp (α p) := by rw [← Finset.sum_mul, Finset.prod_one_add]
        _ ≤ Real.exp (α a) * ∏ p ∈ A', Real.exp (α p) := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            calc _ ≤ ∏ p ∈ N₀, Real.exp (u p * Real.exp (α p)) := Finset.prod_le_prod (fun p _ => by have := mul_nonneg (u0 p) (Real.exp_pos (α p)).le; linarith) fun p _ => by linarith [Real.add_one_le_exp (u p * Real.exp (α p))]
              _ = Real.exp (∑ p ∈ N₀, u p * Real.exp (α p)) := (Real.exp_sum _ _).symm
              _ ≤ _ := Real.exp_le_exp.2 ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hB) fun p _ _ => mul_nonneg (u0 p) (Real.exp_pos _).le).trans (h a))
        _ = _ := Finset.mul_prod_erase A (fun p => Real.exp (α p)) ha

/-! ## lists and their sets of values -/
/-- lists with the set of values `S`, by inclusion and exclusion -/
theorem range_sum [Fintype P] (ζ : P → ℝ) (S : Finset P) (n : ℕ) :
    ∑ q : Fin n → P, (if Finset.univ.image q = S then ∏ i, ζ (q i) else 0) = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (∑ p ∈ T, ζ p) ^ n := by
  have e1 : ∀ T : Finset P, (∑ p ∈ T, ζ p) ^ n = ∑ q : Fin n → P, if Finset.univ.image q ⊆ T then ∏ i, ζ (q i) else 0 := fun T => by
    have h : ∑ p ∈ T, ζ p = ∑ p, if p ∈ T then ζ p else 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h, ← Fin.prod_const, Finset.prod_univ_sum]
    refine Finset.sum_congr (by simp [Fintype.piFinset_univ]) fun q _ => ?_
    split_ifs with h'
    · exact Finset.prod_congr rfl fun i _ => if_pos (h' (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · obtain ⟨p, hp, hT⟩ := Finset.not_subset.1 h'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hT)
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  set R := Finset.univ.image q
  -- ∑_{R ⊆ T ⊆ S} (-1)^{|S \ T|} = 1[R = S]
  by_cases hR : R ⊆ S
  · have h2 : ∏ p ∈ S, ((if p ∈ R then (0:ℝ) else -1) + 1) = if R = S then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun p hp => by rw [if_pos (h ▸ hp), zero_add]
      · obtain ⟨p, hp, hq⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hR, h⟩)
        exact Finset.prod_eq_zero hp (by rw [if_neg hq]; norm_num)
    have h3 : ∏ p ∈ S, ((if p ∈ R then (0:ℝ) else -1) + 1) = ∑ T ∈ S.powerset, (if R ⊆ T then (-1:ℝ) ^ (S \ T).card else 0) := by
      rw [show ∏ p ∈ S, ((if p ∈ R then (0:ℝ) else -1) + 1) = ∏ p ∈ S, (1 + (if p ∈ R then (0:ℝ) else -1)) from Finset.prod_congr rfl fun _ _ => add_comm _ _, Finset.prod_add]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.prod_const_one, one_mul]
      split_ifs with h
      · rw [Finset.prod_congr rfl (g := fun _ => (-1:ℝ)) fun p hp => if_neg fun h' => (Finset.mem_sdiff.1 hp).2 (h h'), Finset.prod_const]
      · obtain ⟨p, hp, hq⟩ := Finset.not_subset.1 h
        exact Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hR hp, hq⟩) (if_pos hp)
    calc _ = (if R = S then (1:ℝ) else 0) * ∏ i, ζ (q i) := by split_ifs <;> simp
      _ = _ := by
        rw [← h2, h3, Finset.sum_mul]
        exact Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
  · rw [if_neg fun h => hR h.le]
    exact (Finset.sum_eq_zero fun T hT => by rw [if_neg fun h => hR (h.trans (Finset.mem_powerset.1 hT)), mul_zero]).symm
/-- **`∑_n (1/n!) ∑_{range q = S} ∏ ζ(q_i) ≤ ∏_{p∈S} (e^{ζ(p)} - 1)`** (partial sums) -/
theorem range_exp [Fintype P] {ζ : P → ℝ} (z0 : ∀ p, 0 ≤ ζ p) (S : Finset P) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) * ∑ q : Fin n → P, (if Finset.univ.image q = S then ∏ i, ζ (q i) else 0) ≤ ∏ p ∈ S, (Real.exp (ζ p) - 1) := by
  have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (∑ p ∈ T, ζ p) ^ n) (∑ T ∈ S.powerset, (-1) ^ (S \ T).card * Real.exp (∑ p ∈ T, ζ p)) := by
    have e : ∀ n : ℕ, ((n.factorial : ℝ)⁻¹) * ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (∑ p ∈ T, ζ p) ^ n = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (((n.factorial : ℝ)⁻¹) • (∑ p ∈ T, ζ p) ^ n) := fun n => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by rw [smul_eq_mul]; ring
    simp only [e]
    refine hasSum_sum fun T _ => HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  have e2 : ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * Real.exp (∑ p ∈ T, ζ p) = ∏ p ∈ S, (Real.exp (ζ p) - 1) := by
    simp only [sub_eq_add_neg]
    rw [Finset.prod_add]
    exact Finset.sum_congr rfl fun T _ => by rw [Finset.prod_const, ← Real.exp_sum, mul_comm]
  rw [← e2]
  simp only [range_sum]
  refine sum_le_hasSum _ (fun n _ => ?_) h
  rw [← range_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => z0 _; exact le_rfl])
/-- **the sum over connected lists that hit `Z`** -/
theorem lists_le [Fintype P] (adj : P → P → Prop) (rf : ∀ p, adj p p) {ζ α : P → ℝ} (z0 : ∀ p, 0 ≤ ζ p) (a0 : ∀ p, 0 ≤ α p)
    (h : ∀ p, ∑ q ∈ Finset.univ.filter (adj p), (Real.exp (ζ q) - 1) * Real.exp (α q) ≤ α p) (Z : P → Prop) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) * ∑ q ∈ (Finset.univ : Finset (Fin n → P)).filter (fun q => (∀ i k, Relation.ReflTransGen (fun a b => adj (q a) (q b)) i k) ∧ ∃ i, Z (q i)), ∏ i, ζ (q i) ≤
      ∑ p ∈ Finset.univ.filter Z, (Real.exp (ζ p) - 1) * Real.exp (α p) := by
  let u : P → ℝ := fun p => Real.exp (ζ p) - 1
  have u0 : ∀ p, 0 ≤ u p := fun p => by have := Real.one_le_exp (z0 p); simp only [u]; linarith
  let C : Finset P → Prop := fun S => ∃ p ∈ S, Z p ∧ Rch adj {p} (S.erase p)
  have conn : ∀ (n : ℕ) (q : Fin n → P), ((∀ i k, Relation.ReflTransGen (fun a b => adj (q a) (q b)) i k) ∧ ∃ i, Z (q i)) → C (Finset.univ.image q) := by
    rintro n q ⟨h1, i, hi⟩
    refine ⟨q i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi, fun x hx => ⟨q i, Finset.mem_singleton_self _, ?_⟩⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hx)
    have := h1 i k
    -- a path in the list; restart whenever it returns to the root
    induction this with
    | refl => exact .refl
    | tail _ h2 ih =>
      rename_i a b _
      by_cases hb : q b = q i
      · rw [hb]
      · by_cases ha : q a = q i
        · exact .single ⟨Finset.mem_erase.2 ⟨hb, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩, ha ▸ h2⟩
        · exact (ih (Finset.mem_erase.2 ⟨ha, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)).tail ⟨Finset.mem_erase.2 ⟨hb, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩, h2⟩
  calc _ ≤ ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) * ∑ S ∈ Finset.univ.filter C, ∑ q : Fin n → P, (if Finset.univ.image q = S then ∏ i, ζ (q i) else 0) := by
        refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_le_sum fun q _ => ?_
        have p0 : 0 ≤ ∏ i, ζ (q i) := Finset.prod_nonneg fun _ _ => z0 _
        split_ifs with hq
        · refine le_trans (le_of_eq (if_pos rfl).symm) (Finset.single_le_sum (f := fun S => if Finset.univ.image q = S then ∏ i, ζ (q i) else 0) (fun S _ => ite_nonneg p0 le_rfl) (Finset.mem_filter.2 ⟨Finset.mem_univ _, conn n q hq⟩))
        · exact Finset.sum_nonneg fun S _ => ite_nonneg p0 le_rfl
    _ = ∑ S ∈ Finset.univ.filter C, ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) * ∑ q : Fin n → P, (if Finset.univ.image q = S then ∏ i, ζ (q i) else 0) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ S ∈ Finset.univ.filter C, ∏ p ∈ S, u p := Finset.sum_le_sum fun S _ => range_exp z0 S N
    _ ≤ ∑ S : Finset P, ∑ p ∈ Finset.univ.filter Z, (if p ∈ S ∧ Rch adj {p} (S.erase p) then u p * ∏ p ∈ S.erase p, u p else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun S _ => ?_
        have g0 : ∀ p, 0 ≤ (if p ∈ S ∧ Rch adj {p} (S.erase p) then u p * ∏ p ∈ S.erase p, u p else 0) := fun p => ite_nonneg (mul_nonneg (u0 _) (Finset.prod_nonneg fun _ _ => u0 _)) le_rfl
        split_ifs with hS
        · obtain ⟨p, h1, h2, h3⟩ := hS
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun p _ => g0 p) (Finset.mem_filter.2 ⟨Finset.mem_univ p, h2⟩))
          rw [if_pos ⟨h1, h3⟩, Finset.mul_prod_erase S u h1]
        · exact Finset.sum_nonneg fun p _ => g0 p
    _ = ∑ p ∈ Finset.univ.filter Z, ∑ S : Finset P, (if p ∈ S ∧ Rch adj {p} (S.erase p) then u p * ∏ p ∈ S.erase p, u p else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ Finset.univ.filter Z, u p * Real.exp (α p) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (u0 p)
        have := sets_le adj rf u0 a0 Finset.univ h _ {p} Finset.univ le_rfl (Finset.Subset.refl _)
        rw [Finset.prod_singleton] at this
        refine le_trans ?_ this
        rw [← Finset.sum_image (f := fun S => ∏ p ∈ S, u p) (g := fun S : Finset P => S.erase p) (fun S hS S' hS' h => ?_)]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => Finset.prod_nonneg fun _ _ => u0 _
          obtain ⟨S', h1, rfl⟩ := Finset.mem_image.1 hS
          exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), (Finset.mem_filter.1 h1).2.2⟩
        · have h1 := (Finset.mem_filter.1 hS).2.1; have h2 := (Finset.mem_filter.1 hS').2.1
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2]; exact congrArg (insert p) h
/-- the same for a finite set of lists with values in any type -/
theorem lists_fin (adj : P → P → Prop) (rf : ∀ p, adj p p) {ζ α : P → ℝ} (z0 : ∀ p, 0 ≤ ζ p) (a0 : ∀ p, 0 ≤ α p)
    (h : ∀ p, ∀ T : Finset P, (∀ q ∈ T, adj p q) → ∑ q ∈ T, (Real.exp (ζ q) - 1) * Real.exp (α q) ≤ α p) (Z : P → Prop) {b : ℝ}
    (hb : ∀ T : Finset P, (∀ q ∈ T, Z q) → ∑ q ∈ T, (Real.exp (ζ q) - 1) * Real.exp (α q) ≤ b) (T : Finset (Σ n : ℕ, Fin n → P))
    (hT : ∀ x ∈ T, (∀ i k, Relation.ReflTransGen (fun a b => adj (x.2 a) (x.2 b)) i k) ∧ ∃ i, Z (x.2 i)) :
    ∑ x ∈ T, ((x.1.factorial : ℝ)⁻¹) * ∏ i, ζ (x.2 i) ≤ b := by
  let Q : Finset P := T.biUnion fun x => Finset.univ.image x.2
  have mQ : ∀ x : T, ∀ i, x.1.2 i ∈ Q := fun x i => Finset.mem_biUnion.2 ⟨x.1, x.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let N := T.sup (fun x => x.1) + 1
  let e : T → (Σ n : ℕ, Fin n → Q) := fun x => ⟨x.1.1, fun i => ⟨x.1.2 i, mQ x i⟩⟩
  let L : Finset (Σ n : ℕ, Fin n → Q) := (Finset.range N).sigma fun n => (Finset.univ : Finset (Fin n → Q)).filter (fun q => (∀ i k, Relation.ReflTransGen (fun a b => adj (q a).1 (q b).1) i k) ∧ ∃ i, Z (q i).1)
  let G : (Σ n : ℕ, Fin n → Q) → ℝ := fun x => ((x.1.factorial : ℝ)⁻¹) * ∏ i, ζ (x.2 i).1
  have G0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => z0 _)
  have ie : Function.Injective e := fun x y h => Subtype.ext (congrArg (fun x : Σ n : ℕ, Fin n → Q => (⟨x.1, fun i => (x.2 i).1⟩ : Σ n : ℕ, Fin n → P)) h)
  calc _ = ∑ x : T, G (e x) := (Finset.sum_coe_sort T (fun x : Σ n : ℕ, Fin n → P => ((x.1.factorial : ℝ)⁻¹) * ∏ i, ζ (x.2 i))).symm
    _ = ∑ x ∈ Finset.univ.image e, G x := (Finset.sum_image fun x _ y _ h => ie h).symm
    _ ≤ ∑ x ∈ L, G x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => G0 _
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun x : Σ n : ℕ, Fin n → P => x.1) x.2)), Finset.mem_filter.2 ⟨Finset.mem_univ _, hT x.1 x.2⟩⟩
    _ = ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) * ∑ q ∈ (Finset.univ : Finset (Fin n → Q)).filter (fun q => (∀ i k, Relation.ReflTransGen (fun a b => adj (q a).1 (q b).1) i k) ∧ ∃ i, Z (q i).1), ∏ i, ζ (q i).1 := by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Q => Z p.1), (Real.exp (ζ p.1) - 1) * Real.exp (α p.1) := by
        refine lists_le (fun a b : Q => adj a.1 b.1) (fun p => rf _) (ζ := fun p : Q => ζ p.1) (α := fun p : Q => α p.1) (fun p => z0 _) (fun p => a0 _) (fun p => ?_) (fun p => Z p.1) N
        have := h p.1 ((Finset.univ.filter fun q : Q => adj p.1 q.1).map ⟨Subtype.val, Subtype.val_injective⟩) fun q hq => by
          obtain ⟨q', h1, rfl⟩ := Finset.mem_map.1 hq; exact (Finset.mem_filter.1 h1).2
        rw [Finset.sum_map] at this; exact this
    _ ≤ b := by
        have := hb ((Finset.univ.filter fun p : Q => Z p.1).map ⟨Subtype.val, Subtype.val_injective⟩) fun q hq => by
          obtain ⟨q', h1, rfl⟩ := Finset.mem_map.1 hq; exact (Finset.mem_filter.1 h1).2
        rw [Finset.sum_map] at this; exact this
end FH.R5
#print axioms FH.R5.lists_fin
