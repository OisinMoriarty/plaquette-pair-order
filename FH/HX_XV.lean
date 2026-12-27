/-
FH.HX_XV: Lemma I.1 with CONNECTED supports (`I_1c`): the letters of the rotated Hamiltonian live on connected sets (`Cn`), as in Part A of the text ("assigned connected set").
Needed for `[n_p, H] = O(|p|)` in (H41). The proofs are those of FH.HX_RotI, FH.HX_SW, FH.HX_XC with the predicate `Cp` carried along.
-/
import FH.HX_XC
import FH.HX_TX

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX

section Cn
variable {L : ℕ} [NeZero L]
/-- neighbours, in the only form that is used: characters differ by at most `|p|` -/
def Ad (a b : HI.Site L) : Prop := ∀ p : HI.Site L, ‖chi p a - chi p b‖ ≤ pinf p
lemma Ad.symm {a b : HI.Site L} (h : Ad a b) : Ad b a := fun p => by rw [norm_sub_rev]; exact h p
/-- connected set -/
def Cn (X : Finset (HI.Site L)) : Prop := ∀ S ⊆ X, S.Nonempty → S ≠ X → ∃ a ∈ S, ∃ b ∈ X, b ∉ S ∧ Ad a b
lemma cn_union {X Y : Finset (HI.Site L)} (hX : Cn X) (hY : Cn Y) (h : (X ∩ Y).Nonempty) : Cn (X ∪ Y) := fun S hS ne hn => by
  obtain ⟨z, hz⟩ := h; have hz := Finset.mem_inter.mp hz
  have key : ∀ Z : Finset (HI.Site L), Cn Z → Z ⊆ X ∪ Y → (S ∩ Z).Nonempty → S ∩ Z ≠ Z → ∃ a ∈ S, ∃ b ∈ X ∪ Y, b ∉ S ∧ Ad a b := fun Z hZ sub n1 n2 => by
    obtain ⟨a, ha, b, hb, hb', r⟩ := hZ (S ∩ Z) Finset.inter_subset_right n1 n2
    exact ⟨a, (Finset.mem_inter.mp ha).1, b, sub hb, fun e => hb' (Finset.mem_inter.mpr ⟨e, hb⟩), r⟩
  by_cases x1 : (S ∩ X).Nonempty
  · by_cases x2 : S ∩ X = X
    · have zS : z ∈ S := by rw [← x2] at hz; exact (Finset.mem_inter.mp hz.1).1
      by_cases y2 : S ∩ Y = Y
      · exact absurd (Finset.Subset.antisymm hS (Finset.union_subset (Finset.inter_eq_right.mp x2) (Finset.inter_eq_right.mp y2))) hn
      · exact key Y hY Finset.subset_union_right ⟨z, Finset.mem_inter.mpr ⟨zS, hz.2⟩⟩ y2
    · exact key X hX Finset.subset_union_left x1 x2
  · have y1 : (S ∩ Y).Nonempty := by
      obtain ⟨s, hs⟩ := ne
      rcases Finset.mem_union.mp (hS hs) with h | h
      · exact absurd ⟨s, Finset.mem_inter.mpr ⟨hs, h⟩⟩ x1
      · exact ⟨s, Finset.mem_inter.mpr ⟨hs, h⟩⟩
    refine key Y hY Finset.subset_union_right y1 fun e => x1 ⟨z, Finset.mem_inter.mpr ⟨?_, hz.1⟩⟩
    rw [← e] at hz; exact (Finset.mem_inter.mp hz.2).1
lemma ad_edge (e : Link L) : Ad e.fst e.snd := fun p => by have := FH.HX.Pm.chi_grad p e; rwa [← map_sub, RCLike.norm_conj] at this
lemma cn_edge (e : Link L) : Cn e.set := fun S hS ne hn => by
  unfold Link.set at hS hn ⊢
  by_cases h1 : e.fst ∈ S
  · by_cases h2 : e.snd ∈ S
    · exact absurd (Finset.Subset.antisymm hS (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)) hn
    · exact ⟨_, h1, _, by simp, h2, ad_edge e⟩
  · obtain ⟨s, hs⟩ := ne
    have h2 : e.snd ∈ S := by
      have := hS hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hs h1
      · exact hs
    exact ⟨_, h2, _, by simp, h1, (ad_edge e).symm⟩
lemma cn_sing (x : HI.Site L) : Cn {x} := fun S hS ne hn => absurd ((Finset.subset_singleton_iff.mp hS).resolve_left ne.ne_empty) hn
lemma cn_univ : Cn (Finset.univ : Finset (HI.Site L)) := fun S _ ne hn => by
  by_contra hc; push_neg at hc
  apply hn; obtain ⟨a, ha⟩ := ne
  have st : ∀ (j : Bool) (x : HI.Site L), x ∈ S → x + e1 L j ∈ S := fun j x hx => by
    by_contra h; exact hc x hx (x + e1 L j) (Finset.mem_univ _) h (ad_edge (x, j))
  have it : ∀ (j : Bool) (m : ℕ) (x : HI.Site L), x ∈ S → x + m • e1 L j ∈ S := fun j m => by
    induction m with
    | zero => intro x hx; rwa [zero_smul, add_zero]
    | succ m ih => intro x hx; rw [succ_nsmul, ← add_assoc]; exact st j _ (ih x hx)
  refine Finset.eq_univ_of_forall fun b => ?_
  have h := it true (b - a).2.val _ (it false (b - a).1.val a ha)
  have e : a + (b - a).1.val • e1 L false + (b - a).2.val • e1 L true = b := by
    unfold e1; ext <;> simp
  rwa [e] at h
/-- a connected set with `m` sites has diameter at most `m` -/
lemma Cn.diam {X : Finset (HI.Site L)} (h : Cn X) {x y : HI.Site L} (hx : x ∈ X) (hy : y ∈ X) (p : HI.Site L) : ‖chi p y - chi p x‖ ≤ X.card * pinf p := by
  classical
  have p0 : 0 ≤ pinf p := (abs_nonneg _).trans (le_max_left _ _)
  let T : ℕ → Finset (HI.Site L) := fun k => X.filter fun z => ‖chi p z - chi p x‖ ≤ k * pinf p
  have mono : ∀ k, T k ⊆ T (k+1) := fun k z hz => by
    have hz := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) p0)⟩
  have xT : ∀ k, x ∈ T k := fun k => Finset.mem_filter.mpr ⟨hx, by rw [sub_self, norm_zero]; positivity⟩
  have key : ∀ k, T k = X ∨ k + 1 ≤ (T k).card := fun k => by
    induction k with
    | zero => exact Or.inr (Finset.card_pos.mpr ⟨x, xT 0⟩)
    | succ k ih =>
      by_cases e : T k = X
      · exact Or.inl (Finset.Subset.antisymm (Finset.filter_subset _ _) (by rw [← e]; exact mono k))
      · have ih := ih.resolve_left e
        obtain ⟨a, ha, b, hb, hb', r⟩ := h (T k) (Finset.filter_subset _ _) ⟨x, xT k⟩ e
        have bT : b ∈ T (k+1) := by
          refine Finset.mem_filter.mpr ⟨hb, ?_⟩
          have h1 := (Finset.mem_filter.mp ha).2; have h2 := r.symm p
          have := norm_add_le (chi p b - chi p a) (chi p a - chi p x); rw [sub_add_sub_cancel] at this; push_cast; linarith
        have : T k ⊂ T (k+1) := Finset.ssubset_iff_subset_ne.mpr ⟨mono k, fun e => hb' (by rw [e]; exact bT)⟩
        exact Or.inr (by have := Finset.card_lt_card this; omega)
  have : T X.card = X := by
    rcases key X.card with h | h
    · exact h
    · have := Finset.card_le_card (Finset.filter_subset (fun z => ‖chi p z - chi p x‖ ≤ (X.card:ℕ) * pinf p) X); exact absurd h (by show ¬ _ ≤ (Finset.filter _ X).card; omega)
  have hy' : y ∈ T X.card := by rw [this]; exact hy
  exact (Finset.mem_filter.mp hy').2
lemma cn_pU {p : Link L × Link L} (h : Mt p.1 p.2) : Cn (pU p) := cn_union (cn_edge _) (cn_edge _) h
/-- letters on connected sets only -/
def Cp (Φ : IA L) : Prop := ∀ X, Φ X ≠ 0 → Cn X
variable {Φ Φ' Ψ : IA L} {k : Bool} {f : ℕ → ℝ} {c c' s : ℝ}
lemma Cp.add (h : Cp Φ) (h' : Cp Φ') : Cp fun X => Φ X + Φ' X := fun X hX => by
  by_cases e : Φ X = 0
  · exact h' X fun e' => hX (by simp only [e, e', add_zero])
  · exact h X e
lemma Cp.smul (h : Cp Φ) (z : ℂ) : Cp fun X => z • Φ X := fun X hX => h X fun e => hX (by simp only [e, smul_zero])
lemma Cp.sum {ι : Type*} (t : Finset ι) {F : ι → IA L} (h : ∀ i, Cp (F i)) : Cp fun X => ∑ i ∈ t, F i X := fun X hX => by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX; exact h i X hi
lemma cp_mk {ι : Type*} [Fintype ι] {X : ι → Finset (HI.Site L)} {F : ι → FOp L} (h : ∀ i, F i ≠ 0 → Cn (X i)) : Cp (mk X F) := fun Z hZ => by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
  by_cases e : X i = Z
  · rw [if_pos e] at hi; rw [← e]; exact h i hi
  · rw [if_neg e] at hi; exact absurd rfl hi
lemma Cp.br (h : Cp Ψ) (h' : Cp Φ) : Cp (FH.HX.br Ψ Φ) := fun Z hZ => by
  obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
  obtain ⟨X, -, hX⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
  by_cases e : Y ∪ X = Z ∧ (Y ∩ X).Nonempty
  · rw [if_pos e] at hX; rw [← e.1]
    refine cn_union (h Y fun z => hX ?_) (h' X fun z => hX ?_) e.2
    · rw [z]; unfold brk; simp
    · rw [z]; unfold brk; simp
  · rw [if_neg e] at hX; exact absurd rfl hX
lemma cp_brn (h : Cp Ψ) (k : ℕ) : ∀ {Φ : IA L}, Cp Φ → Cp (brn Ψ k Φ) := by
  induction k with
  | zero => intro Φ h'; exact h'
  | succ k ih => intro Φ h'; exact ih (h.br h')
lemma cp_Sm (h : Cp Ψ) (h' : Cp Φ) (a : ℕ → ℝ) (m N : ℕ) : Cp (Sm Ψ Φ a m N) := Cp.sum _ fun k => (cp_brn h k h').smul _
lemma cp_one1 (R : FOp L) : Cp (one1 R) := fun X hX => by
  have : X = Finset.univ := by by_contra e; exact hX (if_neg e)
  rw [this]; exact cn_univ
variable (hG : Gn Ψ s) {θ : ℝ} (hθ : 1 ≤ θ)
include hG in
/-- the tail after `N` commutators as one letter -/
lemma tail_c (hp : Cp Ψ) (h : Ok false Φ) (η : ℝ) (hη : 0 ≤ η) (h0 : ∀ m, 0 ≤ f m) {δ : ℝ} (hδ : 0 < δ) : ∃ N0, ∀ N, N0 ≤ N → ∃ T : IA L, (Ok false T ∧ Cp T) ∧ Nm f T δ ∧
    cj (Et (tot Ψ) η) (tot Φ) = tay (tot Ψ) (tot Φ) N η + tot T := by
  have g0 := h0 (Finset.univ : Finset (HI.Site L)).card
  have lim := (((Real.summable_pow_div_factorial (η * (2 * opN (tot Ψ)))).tendsto_atTop_zero).mul_const (f (Finset.univ : Finset (HI.Site L)).card * opN (tot Φ)))
  rw [zero_mul] at lim
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hδ))
  refine ⟨N0, fun N hN => ⟨_, ⟨tail_ok hG h η N, cp_one1 _⟩, nm_one1 ?_, by rw [tot_one1]; abel⟩⟩
  have b := hN0 N hN
  have a := (taylor (tot_sk hG.ok) N (tot Φ) η hη).trans (mul_le_mul_of_nonneg_left (adn_le (tot Ψ) N (tot Φ)) (by positivity))
  refine (mul_le_mul_of_nonneg_left a g0).trans (le_trans (le_of_eq ?_) b.le)
  rw [mul_pow]; ring
include hG hθ in
/-- conjugation of `tot Φ` up to order `m` -/
theorem rotAc (hp : Cp Ψ) (h : Ok false Φ) (h' : Cp Φ) {η : ℝ} (hη : 0 ≤ η) (hq : 24 * s * θ^3 * η ≤ 1/2) (hc : 0 ≤ c) (hn : Nm (fun m => (2 * θ)^m) Φ c) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : IA L, (Ok false V ∧ Cp V) ∧ Nm (fun m => θ^m) V (4 * (24 * s * θ^3 * η)^m * c + δ) ∧ cj (Et (tot Ψ) η) (tot Φ) = tay (tot Ψ) (tot Φ) m η + tot V := by
  obtain ⟨N0, h0⟩ := tail_c hG hp h η hη (f := fun m => θ^m) (fun m => by positivity) hδ
  obtain ⟨T, ⟨t1, t1'⟩, t2, t3⟩ := h0 (max N0 m) (le_max_left _ _)
  have a := Nm_Sm hG hθ (a := fun k => η^k / k.factorial) (A := 1) zero_le_one hη (fun k => ⟨by positivity, by rw [one_mul]⟩) hq hc hn m (max N0 m)
  rw [mul_one] at a
  refine ⟨_, ⟨(ok_Sm hG h (fun k => η^k / k.factorial) m (max N0 m)).add t1, (cp_Sm hp h' _ _ _).add t1'⟩, a.add t2 fun m => by positivity, ?_⟩
  rw [t3, tot_add, tot_Sm hG h, ← add_assoc]; congr 1; unfold tay
  rw [Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (le_max_right _ _)]
include hG hθ in
/-- the same when `[S, B]` is a small interaction, `B = tot Φ₀` not -/
theorem rotBc (hp : Cp Ψ) {Φ₀ : IA L} (h₀ : Ok false Φ₀) (h : Ok false Φ) (h' : Cp Φ) (hb : brk (tot Ψ) (tot Φ₀) = tot Φ) {η : ℝ} (hη : 0 ≤ η) (hq : 24 * s * θ^3 * η ≤ 1/2) (hc : 0 ≤ c)
    (hn : Nm (fun m => (2 * θ)^m) Φ c) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : IA L, (Ok false V ∧ Cp V) ∧ Nm (fun m => θ^m) V (4 * η * (24 * s * θ^3 * η)^m * c + δ) ∧ cj (Et (tot Ψ) η) (tot Φ₀) = tay (tot Ψ) (tot Φ₀) (m+1) η + tot V := by
  obtain ⟨N0, h0⟩ := tail_c hG hp h₀ η hη (f := fun m => θ^m) (fun m => by positivity) hδ
  obtain ⟨T, ⟨t1, t1'⟩, t2, t3⟩ := h0 (max N0 m + 1) ((le_max_left _ _).trans (Nat.le_succ _))
  have a := Nm_Sm hG hθ (a := fun k => η^(k+1) / (k+1).factorial) (A := η) hη hη (fun k => ⟨by positivity, by
    show η^(k+1) / ((k+1).factorial : ℝ) ≤ _
    rw [Nat.factorial_succ, pow_succ, mul_comm (η^k), mul_div_assoc]; push_cast
    gcongr
    have : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have : (0:ℝ) ≤ k := Nat.cast_nonneg _; nlinarith⟩) hq hc hn m (max N0 m)
  refine ⟨_, ⟨(ok_Sm hG h (fun k => η^(k+1) / (k+1).factorial) m (max N0 m)).add t1, (cp_Sm hp h' _ _ _).add t1'⟩, a.add t2 fun m => by positivity, ?_⟩
  rw [t3, tot_add, tot_Sm hG h, ← add_assoc]; congr 1; unfold tay
  rw [Finset.range_eq_Ico, ← hb, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (m+1)) (Nat.succ_le_succ (le_max_right N0 m))]; congr 1
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show m + 1 + k = m + k + 1 by ring]; rfl
end Cn

section SW
variable {L : ℕ} [NeZero L] {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 2000000 in
/-- **Lemma A.4** with a finite remainder -/
theorem SWc : ∃ C ε1 : ℝ, 0 ≤ C ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε < ε1 → ∀ (L : ℕ) [NeZero L], ∃ V : IA L, (Ok false V ∧ Cp V) ∧ Nm (fun m => (2:ℝ)^m) V (C * ε^3) ∧
    cj (Urot D L ε) (H0 D L + (ε:ℂ) • WW D L) = H0 D L + (ε:ℂ) • ∑ e, (We D L e - Oe D L e) + ((ε^2:ℝ):ℂ) • ∑ p, (A2' D L p - O2 D L p) + tot V := by
  have w0 := wc_nn D; have a0 := aB_nn D
  have g10 : 0 ≤ g1 D := by unfold g1; positivity
  have g20 : 0 ≤ g2 D := by unfold g2; positivity
  -- constants
  set cO : ℝ := 4 * ((2*4)^2 * (2 * wc' D)) with hcO
  set cW : ℝ := 4 * ((2*4)^2 * wc' D) with hcW
  set k1 : ℝ := 24 * g1 D * 4^3 with hk1
  set k2 : ℝ := 24 * g2 D * 2^3 with hk2
  set cO2 : ℝ := 64 * ((2*2)^4 * (2 * aB D)) with hcO2
  set cQ : ℝ := 4 * ((2*2)^2 * (3 * wc' D)) with hcQ
  set cA : ℝ := 64 * ((2*2)^4 * aB D) with hcA
  set V12 : ℝ := (4 * k1^2 * cO + 1) + (4 * k1^2 * cW + 1) with hV12
  set cG : ℝ := cQ + cA + V12 with hcG
  have cO0 : 0 ≤ cO := by positivity
  have cW0 : 0 ≤ cW := by positivity
  have k10 : 0 ≤ k1 := by positivity
  have k20 : 0 ≤ k2 := by positivity
  have cO20 : 0 ≤ cO2 := by positivity
  have cQ0 : 0 ≤ cQ := by positivity
  have cA0 : 0 ≤ cA := by positivity
  have V0 : 0 ≤ V12 := by positivity
  have cG0 : 0 ≤ cG := by positivity
  refine ⟨V12 + (4 * k2 * cO2 + 1) + (4 * k2 * cG + 1), min 1 (1 / (2 * (k1 + k2 + 1))), by positivity, by positivity, min_le_left _ _, fun ε h0 hl L nz => ?_⟩
  have l1 : ε < 1 := hl.trans_le (min_le_left _ _)
  have l2 : (k1 + k2 + 1) * ε ≤ 1/2 := by
    have := hl.trans_le (min_le_right _ _); rw [lt_div_iff₀ (by positivity)] at this; linarith
  have e2 : ε^2 ≤ ε := by nlinarith
  have e3 : ε^3 ≤ ε := by nlinarith [sq_nonneg ε]
  have e32 : ε^3 ≤ ε^2 := by nlinarith [sq_nonneg ε]
  have e43 : ε^4 ≤ ε^3 := by nlinarith [pow_pos h0 3]
  have q1 : 24 * g1 D * 4^3 * ε ≤ 1/2 := by rw [← hk1]; nlinarith
  have q2 : 24 * g2 D * 2^3 * ε^2 ≤ 1/2 := by rw [← hk2]; nlinarith
  have cS1 : Cp (iS1 D L) := cp_mk fun e _ => cn_edge e
  -- first rotation
  have oO : Ok false (mk Link.set fun e => -Oe D L e) := ok_mk (fun e => .neg (Oe_al hD e)) set_ne (fun e => .neg (Oe_cs hD e)) fun e => by simpa using (Oe_hm e).neg
  have oW : Ok false (mk Link.set (We D L)) := ok_mk We_al set_ne We_cs fun e => by simpa using We_hm e
  obtain ⟨V1, ⟨v1o, w1⟩, v1n, v1e⟩ := rotBc (gn1 hD) (θ := 4) (by norm_num) cS1 (ok_H0 (D := D)) oO (cp_mk fun e _ => cn_edge e) (by rw [tot_H0, br1 hD, tot_mk, Finset.sum_neg_distrib]) h0.le q1 cO0
    (nm_edge (θ := 2*4) (by norm_num) (a := 2 * wc' D) (by positivity) fun e => (opN_neg _).trans (Oe_le hD e)) 2 (δ := ε^3) (by positivity)
  obtain ⟨V2, ⟨v2o, w2⟩, v2n, v2e⟩ := rotAc (gn1 hD) (θ := 4) (by norm_num) cS1 oW (cp_mk fun e _ => cn_edge e) h0.le q1 cW0
    (nm_edge (θ := 2*4) (by norm_num) (a := wc' D) (by positivity) fun e => We_le e) 2 (δ := ε^2) (by positivity)
  rw [tot_H0] at v1e; rw [tot_mk] at v2e
  -- `Φ_G`
  have oQ : Ok false (mk Link.set fun e => We D L e - Oe D L e) := ok_mk (fun e => .sub (We_al e) (Oe_al hD e)) set_ne (fun e => (We_cs e).sub (Oe_cs hD e)) fun e => by simpa using (We_hm e).sub (Oe_hm e)
  have p4 : ∀ m : ℕ, (0:ℝ) ≤ 4^m := fun m => by positivity
  have oG := ((oQ.smul ε).add ((A2_ok hD).smul (ε^2))).add (v1o.add (v2o.smul ε))
  have nV12 : Nm (fun m => (4:ℝ)^m) (fun X => V1 X + (ε:ℂ) • V2 X) (V12 * ε^3) := by
    refine (v1n.add (v2n.smul p4 ε h0.le) p4).mono (fun _ => le_rfl) (le_of_eq ?_)
    rw [hV12, ← hk1]; ring
  have nG : Nm (fun m => (2*2:ℝ)^m) (fun X => ((ε:ℂ) • (mk Link.set fun e => We D L e - Oe D L e) X + ((ε^2:ℝ):ℂ) • mk pU (A2' D L) X) + (V1 X + (ε:ℂ) • V2 X)) (cG * ε) := by
    have p4' : ∀ m : ℕ, (0:ℝ) ≤ (2*2)^m := fun m => by positivity
    have a := nm_edge (L := L) (F := fun e => We D L e - Oe D L e) (θ := 2*2) (by norm_num) (a := 3 * wc' D) (by positivity) fun e => (opN_sub _ _).trans (by have := We_le (D := D) e; have := Oe_le hD e; linarith)
    have b := nm_pair (L := L) (F := A2' D L) (θ := 2*2) (by norm_num) a0 (fun p => A2_le hD _ _) fun p h => A2_far hD h
    refine (((a.smul p4' ε h0.le).add (b.smul p4' (ε^2) (by positivity)) p4').add (nV12.mono (fun m => by norm_num) le_rfl) p4').mono (fun _ => le_rfl) ?_
    rw [← hcQ, ← hcA, hcG]; nlinarith [mul_le_mul_of_nonneg_left e2 cA0, mul_le_mul_of_nonneg_left e3 V0]
  have cG' : Cp (fun X => ((ε:ℂ) • (mk Link.set fun e => We D L e - Oe D L e) X + ((ε^2:ℝ):ℂ) • mk pU (A2' D L) X) + (V1 X + (ε:ℂ) • V2 X)) :=
    (((cp_mk fun e _ => cn_edge e).smul _).add ((cp_mk fun p hp => cn_pU (by by_contra h; exact hp (A2_far hD h))).smul _)).add (w1.add (w2.smul _))
  have cS2 : Cp (iS2 D L) := cp_mk fun p hp => cn_pU (by by_contra h; exact hp (by unfold F2; rw [if_neg h]))
  -- second rotation
  obtain ⟨V3, ⟨v3o, w3⟩, v3n, v3e⟩ := rotBc (gn2 hD) (θ := 2) (by norm_num) cS2 (ok_H0 (D := D)) (O2_ok hD (L := L)) (cp_mk fun p hp => cn_pU (by by_contra h; exact hp (by unfold O2; rw [if_neg h, neg_zero]))) (by rw [tot_H0, br2 hD, tot_mk, Finset.sum_neg_distrib]) (sq_nonneg ε) q2 cO20
    (nm_pair (θ := 2*2) (by norm_num) (a := 2 * aB D) (by positivity) (fun p => (opN_neg _).trans (by
      unfold O2; split_ifs
      · exact (offX_le hD _ _).trans (by have := A2_le hD p.1 p.2; linarith)
      · rw [opN_zero']; positivity)) fun p h => by unfold O2; rw [if_neg h, neg_zero]) 1 (δ := ε^3) (by positivity)
  obtain ⟨V4, ⟨v4o, w4⟩, v4n, v4e⟩ := rotAc (gn2 hD) (θ := 2) (by norm_num) cS2 oG cG' (sq_nonneg ε) q2 (by positivity : 0 ≤ cG * ε) nG 1 (δ := ε^3) (by positivity)
  rw [tot_H0] at v3e
  have p2 : ∀ m : ℕ, (0:ℝ) ≤ 2^m := fun m => by positivity
  refine ⟨_, ⟨((v1o.add (v2o.smul ε)).add v3o).add v4o, ((w1.add (w2.smul _)).add w3).add w4⟩, ?_, ?_⟩
  · refine (((nV12.mono (fun m => pow_le_pow_left₀ (by norm_num) (by norm_num) m) le_rfl).add v3n p2).add v4n p2).mono (fun _ => le_rfl) ?_
    have x1 : 4 * ε^2 * (24 * g2 D * 2^3 * ε^2)^1 * cO2 = (4 * k2 * cO2) * ε^4 := by rw [hk2]; ring
    have x2 : 4 * (24 * g2 D * 2^3 * ε^2)^1 * (cG * ε) = (4 * k2 * cG) * ε^3 := by rw [hk2]; ring
    rw [x1, x2]; have := mul_le_mul_of_nonneg_left e43 (show 0 ≤ 4 * k2 * cO2 by positivity); nlinarith
  · have eU : Urot D L ε = Et (tot (iS2 D L)) (ε^2) * Et (tot (iS1 D L)) ε := by rw [tot_S1, tot_S2]; rfl
    have cc : ∀ A : FOp L, cj (Urot D L ε) A = cj (Et (tot (iS2 D L)) (ε^2)) (cj (Et (tot (iS1 D L)) ε) A) := fun A => by
      rw [eU]; unfold cj; rw [conjTranspose_mul]; simp only [mul_assoc]
    -- after the first rotation
    have t1 : cj (Et (tot (iS1 D L)) ε) (H0 D L + (ε:ℂ) • WW D L) = H0 D L + tot (fun X => ((ε:ℂ) • (mk Link.set fun e => We D L e - Oe D L e) X + ((ε^2:ℝ):ℂ) • mk pU (A2' D L) X) + (V1 X + (ε:ℂ) • V2 X)) := by
      rw [cj_add, cj_smul, v1e, show WW D L = ∑ e, We D L e from rfl, v2e, tot_add, tot_add, tot_add, tot_smul, tot_smul, tot_smul, tot_mk, tot_mk, ← br1W]
      rw [tay3, tay2, br1 hD]
      have eB : ∑ e, Be D L e = ∑ e, We D L e - (1/2:ℂ) • ∑ e, Oe D L e := by unfold Be; rw [Finset.sum_sub_distrib, Finset.smul_sum]; rfl
      rw [eB, Finset.sum_sub_distrib]
      generalize ∑ e, We D L e = W; generalize ∑ e, Oe D L e = O; generalize tot (iS1 D L) = S; generalize tot V1 = X1; generalize tot V2 = X2
      rw [ofR_sq]; generalize Complex.ofReal ε = z; unfold brk
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [cc, t1, cj_add, v3e, v4e]; repeat rw [tot_add]
    rw [ tot_smul, tot_smul, tot_smul, tot_mk, tot_mk]
    rw [tay2, tay1, br2 hD]
    rw [Finset.sum_sub_distrib (f := A2' D L)]
    generalize ∑ e, (We D L e - Oe D L e) = W; generalize ∑ p, O2 D L p = O; generalize ∑ p, A2' D L p = A; generalize tot V1 = X1; generalize tot V2 = X2; generalize tot V3 = X3; generalize tot V4 = X4
    rw [ofR_sq]; generalize Complex.ofReal ε = z; module
end SW

lemma cn_ix {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] (κ ε : ℝ) (i : Ix L) : ixF D L κ ε i ≠ 0 → Cn (ixX i) := by
  rcases i with e | p | e
  · exact fun _ => cn_edge e
  · intro h; refine cn_pU (p := p) ?_
    by_contra hm; apply h
    show D.QX (pU p) * (_ • A2 D L p.1 p.2) * D.QX (pU p) = 0; rw [A2_far hD hm]; simp
  · exact fun _ => cn_edge e
/-- `I_1s` with connected supports -/
def I_1c (D : Local) (C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ : ℝ,
    ∃ (a : HI.Site L → FOp L) (nD nV : ℕ) (X : Fin nD → Finset (HI.Site L)) (DX : Fin nD → FOp L)
      (X' : Fin nV → Finset (HI.Site L)) (VX : Fin nV → FOp L),
      Hmu D L ε μ = ((0:ℝ):ℂ) • 1 + ∑ x, a x + Exch D.bF - (μ:ℂ) • Qop L + ∑ i, DX i + ∑ i, VX i ∧
      (∀ x, Herm (a x) ∧ EvenOn' {x} (a x) ∧ a x * Qop L = Qop L * a x ∧ a x = D.qF x * a x * D.qF x ∧
        ∀ v, D.g / ε^2 * (ev v (D.qF x)).re ≤ (ev v (a x)).re) ∧
      (∀ i, Herm (DX i) ∧ EvenOn' (X i) (DX i) ∧ DX i * Qop L = Qop L * DX i ∧ DX i = D.QX (X i) * DX i * D.QX (X i) ∧ (DX i ≠ 0 → Cn (X i))) ∧
      (∀ i, Herm (VX i) ∧ EvenOn' (X' i) (VX i) ∧ VX i * Qop L = Qop L * VX i ∧ (X' i).Nonempty ∧ (VX i ≠ 0 → Cn (X' i))) ∧
      (∀ x, ∑ i, (if x ∈ X i then ((X i).card:ℝ)^6 * opN (DX i) else 0) ≤ C / ε) ∧
      ∀ x, ∑ i, (if x ∈ X' i then ((X' i).card:ℝ)^6 * opN (VX i) else 0) ≤ C * ε

set_option maxHeartbeats 1000000 in
/-- **Lemma I.1** with `c_L = 0`, sixth powers and connected supports -/
theorem I_1c_proof {D : Local} (hD : D.Good) : ∃ C1 ε1 : ℝ, 0 ≤ C1 ∧ 0 < ε1 ∧ I_1c D C1 ε1 := by
  obtain ⟨C, ε1, hC, h1, h1', hSW⟩ := SWc hD
  have Jne : D.Js ≠ 0 := by have := hD.Jval.2; intro h; rw [h] at this; norm_num at this
  have ha : 0 < D.aStar := by unfold Local.aStar; positivity
  have w0 := wc_nn D; have a0 := aB_nn D; have c0 := cF_nn D
  refine ⟨(256 * wc' D + 262144 * aB D + 256 * cF D + 1100 * C) / D.aStar, ε1, by positivity, h1, fun ε h0 hl L nz hE hL μ => ?_⟩
  have e1 : ε ≤ 1 := (hl.trans_le h1').le
  obtain ⟨V, ⟨vo, vc⟩, vn, ve⟩ := hSW ε h0 hl L
  set κ : ℝ := (D.aStar * ε^2)⁻¹ with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ * ε = 1 / (D.aStar * ε) := by rw [hκ]; field_simp
  have k2 : κ * ε^2 = 1 / D.aStar := by rw [hκ]; field_simp
  have k2' : κ * ε^2 ≤ 1 / (D.aStar * ε) := by rw [k2]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have kJ : κ * ε^2 * (2 * D.Js) = -1 := by
    rw [k2]; unfold Local.aStar; rw [abs_of_neg (by have := hD.Jval.2; norm_num at this ⊢; linarith)]; field_simp
  let eD := (Fintype.equivFin (Ix L)).symm
  let eV := (Fintype.equivFin {X : Finset (HI.Site L) // X.Nonempty}).symm
  -- facts on the letters
  have hal : ∀ i : Ix L, Al (oT L) (ixX i) false (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact .smul _ (We_al e)
    · exact .smul _ (A2_al hD _ _)
    · exact .smul _ (ph_al e)
  have hcs : ∀ i : Ix L, Cons (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact (We_cs e).smul _
    · exact (A2_cs hD _ _).smul _
    · exact (ph_cs e).smul _
  have hhm : ∀ i : Ix L, Herm (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact (We_hm e).rsmul _
    · exact (A2_herm D L _ _).rsmul _
    · exact (ph_hm e).rsmul _
  have qq : ∀ X, D.QX X * D.QX X = (D.QX X : FOp L) := QX_sq hD
  have hF : ∀ i, opN (ixF D L κ ε i) ≤ opN (ixB D L κ ε i) := fun i => by
    have := tri_le hD (QX_le1 hD (ixX i)) (le_refl (opN (ixB D L κ ε i))) (QX_le1 hD (ixX i)); unfold ixF; linarith
  have hx_q : ∀ x : HI.Site L, D.hx (oT L) x = D.qF x * D.hx (oT L) x * D.qF x := fun x => by
    have a := hx_p hD (o := oT L) x
    have b : D.pS x * D.hx (oT L) x = 0 := by have := congrArg conjTranspose a; rwa [conjTranspose_mul, pS_star, show (D.hx (oT L) x)ᴴ = _ from hx_herm D _ _, conjTranspose_zero] at this
    unfold Local.qF; rw [mul_sub, mul_one, sub_mul, one_mul, b, sub_zero, a, sub_zero]
  refine ⟨fun x => (κ:ℂ) • D.hx (oT L) x, _, _, fun i => ixX (eD i), fun i => ixF D L κ ε (eD i), fun i => (eV i).1, fun i => (κ:ℂ) • V (eV i).1, ?_, fun x => ⟨?_, ?_, ?_, ?_, fun v => ?_⟩, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, (eV i).2, fun h => vc _ fun e => h ((congrArg (fun A => (κ:ℂ) • A) e).trans (smul_zero _))⟩, fun x => ?_, fun x => ?_⟩
  · -- the identity
    have sV : ∑ i, (κ:ℂ) • V (eV i).1 = (κ:ℂ) • tot V := by
      rw [Equiv.sum_comp eV (fun X => (κ:ℂ) • V X.1), ← Finset.smul_sum]; congr 1; unfold tot
      refine (Finset.sum_map Finset.univ (Function.Embedding.subtype fun X : Finset (HI.Site L) => X.Nonempty) V).symm.trans (Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_)
      have : X = ∅ := by
        by_contra hc; exact hX (Finset.mem_map.mpr ⟨⟨X, Finset.nonempty_iff_ne_empty.mpr hc⟩, Finset.mem_univ _, rfl⟩)
      rw [this]; exact vo.emp
    have sD : ∑ i, ixF D L κ ε (eD i) = ((κ * ε : ℝ):ℂ) • ∑ e, (We D L e - Oe D L e) + (((κ * ε^2 : ℝ):ℂ) • ∑ p, D.QX (pU p) * A2' D L p * D.QX (pU p) + ((-(κ * ε^2) : ℝ):ℂ) • ∑ e : Link L, D.QX e.set * phiE D L e * D.QX e.set) := by
      rw [Equiv.sum_comp eD (ixF D L κ ε), Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        have d := FH.AR.diag_part (D.PX e.set) (We D L e)
        rw [PWP hD (by omega) e, zero_add] at d
        show D.QX e.set * (_ • We D L e) * D.QX e.set = _
        rw [mul_smul_comm, smul_mul_assoc]; congr 1; exact d.symm
      · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
        · show D.QX (pU e) * (_ • A2' D L e) * D.QX (pU e) = _; rw [mul_smul_comm, smul_mul_assoc]
        · show D.QX e.set * (_ • phiE D L e) * D.QX e.set = _; rw [mul_smul_comm, smul_mul_assoc]
    have cjd : Urot D L ε * (Hel D L ε - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L) * (Urot D L ε)ᴴ = cj (Urot D L ε) (H0 D L + (ε:ℂ) • WW D L) := by rw [Hel_split]; rfl
    unfold Hmu Hhat; rw [cjd, ve, second_order hD (by omega), sV, sD, ← Finset.smul_sum, ← hκ]
    exact assemble kJ _ _ _ _ _ _ _ _ _
  · exact (hx_herm D _ _).rsmul _
  · exact (Al.smul _ (Al.hx x (Finset.mem_singleton_self x))).even
  · exact ((hx_cons _ x).smul _).commQ
  · rw [mul_smul_comm, smul_mul_assoc, ← hx_q]
  · have g := hx_gap hD (o := oT L) x v
    have e : ev v ((κ:ℂ) • D.hx (oT L) x) = (κ:ℂ) * ev v (D.hx (oT L) x) := by unfold ev; rw [act_smul, inner_smul_right]
    rw [e, Complex.re_ofReal_mul]
    have : D.g / ε^2 = κ * 0.018 := by rw [hκ]; unfold Local.g; field_simp
    rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left g k0.le
  · show Herm (D.QX _ * _ * D.QX _); unfold Herm
    rw [conjTranspose_mul, conjTranspose_mul, show (D.QX (ixX (eD i)))ᴴ = _ from QX_herm D _, show (ixB D L κ ε (eD i))ᴴ = _ from hhm _, mul_assoc]
  · have q := Al.QX (o := oT L) hD (X := ixX (eD i)); exact ((q.mul' (hal _)).mul' q).even
  · exact (((QX_cons hD _).mul (hcs _)).mul (QX_cons hD _)).commQ
  · show D.QX _ * _ * D.QX _ = D.QX _ * (D.QX _ * _ * D.QX _) * D.QX _
    simp only [mul_assoc, qq]; simp only [← mul_assoc, qq]
  · exact cn_ix hD κ ε (eD i)
  · exact (show Herm (V (eV i).1) by simpa using vo.sy (eV i).1).rsmul _
  · exact (Al.smul _ (vo.al _)).even
  · exact ((vo.cs _).smul _).commQ
  · -- incident sums of the `Q`-letters
    rw [Equiv.sum_comp eD fun i => if x ∈ ixX i then ((ixX i).card:ℝ)^6 * opN (ixF D L κ ε i) else 0, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have ke : 0 < 1 / (D.aStar * ε) := by positivity
    have s1 : ∀ e : Link L, (if x ∈ e.set then (e.set.card:ℝ)^6 * opN (ixF D L κ ε (.inl e)) else 0) ≤ if x ∈ e.set then 2^6 * (1 / (D.aStar * ε) * wc' D) else 0 := fun e => by
      split_ifs
      · refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast set_card e) 6) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), k1]; exact mul_le_mul_of_nonneg_left (We_le e) ke.le
      · exact le_rfl
    have s3 : ∀ e : Link L, (if x ∈ e.set then (e.set.card:ℝ)^6 * opN (ixF D L κ ε (.inr (.inr e))) else 0) ≤ if x ∈ e.set then 2^6 * (1 / (D.aStar * ε) * cF D) else 0 := fun e => by
      split_ifs
      · refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast set_card e) 6) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul k2' (ph_le e) (opN_nonneg _) ke.le
      · exact le_rfl
    have s2 : ∀ p : Link L × Link L, (if x ∈ pU p then ((pU p).card:ℝ)^6 * opN (ixF D L κ ε (.inr (.inl p))) else 0) ≤ if x ∈ p.1.set ∪ p.2.set ∧ Mt p.1 p.2 then 4^6 * (1 / (D.aStar * ε) * aB D) else 0 := fun p => by
      by_cases hm : Mt p.1 p.2
      · by_cases hx : x ∈ pU p
        · rw [if_pos hx, if_pos ⟨hx, hm⟩]
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast pU_card p) 6) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul k2' (A2_le hD _ _) (opN_nonneg _) ke.le
        · rw [if_neg hx, if_neg fun h => hx h.1]
      · have z : ixF D L κ ε (.inr (.inl p)) = 0 := by
          show D.QX (pU p) * (_ • A2 D L p.1 p.2) * D.QX (pU p) = 0; rw [A2_far hD hm]; simp
        rw [z, opN_zero', mul_zero, ite_self, if_neg fun h => hm h.2]
    have t1 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s1 e).trans (edges_at x (by positivity))
    have t2 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s2 e).trans (pairs_at x (by positivity))
    have t3 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s3 e).trans (edges_at x (by positivity))
    refine (add_le_add t1 (add_le_add t2 t3)).trans ?_
    rw [div_div]
    have : (256 * wc' D + 262144 * aB D + 256 * cF D + 1100 * C) / (D.aStar * ε) = 1 / (D.aStar * ε) * (256 * wc' D + 262144 * aB D + 256 * cF D + 1100 * C) := by ring
    rw [this]; nlinarith [mul_nonneg ke.le hC]
  · -- incident sums of `V`
    rw [Equiv.sum_comp eV fun X => if x ∈ X.1 then (X.1.card:ℝ)^6 * opN ((κ:ℂ) • V X.1) else 0]
    have s : ∑ X : {X : Finset (HI.Site L) // X.Nonempty}, (if x ∈ X.1 then (X.1.card:ℝ)^6 * opN ((κ:ℂ) • V X.1) else 0) ≤ ∑ X : Finset (HI.Site L), (if x ∈ X then (X.card:ℝ)^6 * opN ((κ:ℂ) • V X) else 0) := by
      refine (Finset.sum_map Finset.univ (Function.Embedding.subtype _) fun X : Finset (HI.Site L) => if x ∈ X then (X.card:ℝ)^6 * opN ((κ:ℂ) • V X) else 0).symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun X _ _ => ?_)
      split_ifs
      · have := opN_nonneg ((κ:ℂ) • V X); positivity
      · exact le_rfl
    refine s.trans ?_
    calc _ ≤ ∑ X : Finset (HI.Site L), 1100 * κ * (if x ∈ X then 2^X.card * opN (V X) else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          split_ifs
          · have a := six_le X.card; have b := opN_smul' (κ:ℂ) (V X)
            rw [Complex.norm_real, Real.norm_of_nonneg k0.le] at b
            calc _ ≤ (1100 * 2^X.card) * (κ * opN (V X)) := mul_le_mul a b (opN_nonneg _) (by positivity)
              _ = _ := by ring
          · simp
      _ ≤ 1100 * κ * (C * ε^3) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (vn x) (by positivity)
      _ = 1100 * C / D.aStar * ε := by rw [hκ]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ ha.le) h0.le; linarith
end FH.HX.Pe
#print axioms FH.HX.Pe.I_1c_proof
