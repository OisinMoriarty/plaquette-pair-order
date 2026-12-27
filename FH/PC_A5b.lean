/-
FH.PC_A5b: **norms of the letters, Lemma A.5(3),(4)**: there is one constant `K` for the plaquette data, independent of the torus and of `ε`, such that the norms of the letters of degree 1, 2, `n ≥ 3` whose set contains a given site add up to at most `K/ε`, `K`, `K^n ε^{n-2}` (`norms_of`). The numerical constants of the text are not proved here.
Counting: words of touching hops (`fold_sum`), factorials of (A9) against the growth of the set (`HX.U.pdT_le`), place of the first hop (`fold_loc`). No axioms, no `sorry`.
-/
import FH.PC_A6
import FH.HX_UD
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm
open scoped Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PC
open FH.HX.U (pdT pdT_nn pdT_succ pdT_mono pdT_le)
/-! ## words -/
section words
variable {J : Type} [Fintype J] [DecidableEq J]
variable (J) in
def Ln : ℕ → Finset (List J)
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ Ln n).image fun p : J × List J => p.1 :: p.2
lemma mem_Ln : ∀ (l : List J), l ∈ Ln J l.length
  | [] => by unfold Ln; simp
  | a :: l => Finset.mem_image.2 ⟨(a, l), Finset.mem_product.2 ⟨Finset.mem_univ _, mem_Ln l⟩, rfl⟩
lemma len_Ln : ∀ (n : ℕ) (l : List J), l ∈ Ln J n → l.length = n
  | 0, l, h => by unfold Ln at h; rw [Finset.mem_singleton.1 h]; rfl
  | n+1, l, h => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    rw [List.length_cons, len_Ln n _ (Finset.mem_product.1 hp).2]
lemma sum_Ln (n : ℕ) (f : List J → ℝ) : ∑ l ∈ Ln J (n+1), f l = ∑ j, ∑ l ∈ Ln J n, f (j :: l) := by
  show ∑ l ∈ (Finset.univ ×ˢ Ln J n).image _, f l = _
  rw [Finset.sum_image, Finset.sum_product]
  intro p _ q _ h; exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
/-- a sum of nonnegative terms over a covered set -/
lemma cover {ι κ : Type} (I : Finset ι) (T : Finset κ) (gg : κ → ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i ∈ I, f i ≠ 0 → ∃ t ∈ T, gg t = i) : ∑ i ∈ I, f i ≤ ∑ t ∈ T, f (gg t) := by
  classical
  calc _ = ∑ i ∈ I.filter fun i => f i ≠ 0, f i := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ i ∈ T.image gg, f i := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨a, c⟩ := Finset.mem_filter.1 hi; obtain ⟨t, ht, e⟩ := h i a c; exact Finset.mem_image.2 ⟨t, ht, e⟩) fun _ _ _ => h0 _
    _ ≤ _ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := gg) (t := T.image gg) fun t ht => Finset.mem_image_of_mem _ ht]
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨t, ht, e⟩ := Finset.mem_image.1 hi
        calc f i = f (gg t) := by rw [e]
          _ ≤ _ := Finset.single_le_sum (f := fun t => f (gg t)) (fun _ _ => h0 _) (Finset.mem_filter.2 ⟨ht, e⟩)
end words
section S
variable {D : Local} (hD : D.Good) {s : FHG.Shape} (hG : Gr4 (bfs (s := s)) bsn)
/-- neighbourhood of a set -/
def nb (Y : Finset s.V) : Finset s.V := Y ∪ (Edg bfs bsn Y).biUnion (gs2 bfs bsn)
lemma nb_sub (Y : Finset s.V) : Y ⊆ nb Y := Finset.subset_union_left
lemma nb_mono {Y Z : Finset s.V} (h : Y ⊆ Z) : nb Y ⊆ nb Z :=
  Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.biUnion_subset_biUnion_of_subset_left _ h))
lemma nbn_mono (n : ℕ) {Y Z : Finset s.V} (h : Y ⊆ Z) : nb^[n] Y ⊆ nb^[n] Z := by
  induction n generalizing Y Z with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (nb_mono h)
lemma nbn_sub (n : ℕ) (Y : Finset s.V) : Y ⊆ nb^[n] Y := by
  induction n generalizing Y with
  | zero => exact subset_rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (nb_sub Y).trans (ih _)
include hG in
lemma nb_card (Y : Finset s.V) : (nb Y).card ≤ 9 * Y.card := by
  have a := Edg_c hG Y
  have c : ((Edg bfs bsn Y).biUnion (gs2 bfs bsn)).card ≤ (Edg bfs bsn Y).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e _ => g2c e
  have := Finset.card_union_le Y ((Edg bfs bsn Y).biUnion (gs2 bfs bsn))
  unfold nb; omega
include hG in
lemma nbn_card (n : ℕ) (Y : Finset s.V) : (nb^[n] Y).card ≤ 9 ^ n * Y.card := by
  induction n generalizing Y with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply]; refine (ih _).trans ?_; rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (nb_card hG Y)
/-- fold of commutators -/
abbrev fo {J : Type} (F : J → As s) (l : List J) (B : As s) : As s := l.foldl (fun B j => FH.PA.br s (F j) B) B
/-- a family of letters with sets of at most `k` sites, norm `σ`, at most `c` per site, extension `r` -/
structure St {J : Type} [Fintype J] (F : J → As s) (k c r : ℕ) (σ : ℝ) : Prop where
  card : ∀ j, (F j).1.card ≤ k
  nrm : ∀ j, opN (F j).2 ≤ σ
  cnt : ∀ Y : Finset s.V, ∃ N : Finset J, N.card ≤ c * Y.card ∧ ∀ j, (F j).2 ≠ 0 → ¬ Disjoint (F j).1 Y → j ∈ N
  loc : ∀ j, (F j).2 ≠ 0 → ∀ y ∈ (F j).1, ∀ y' ∈ (F j).1, ∀ Y, y ∈ Y → y' ∈ nb^[r] Y
section fold
variable {J : Type} [Fintype J] [DecidableEq J] {F : J → As s} {k c r : ℕ} {σ : ℝ}
lemma br_nrm (A B : As s) : opN (FH.PA.br s A B).2 ≤ 2 * (opN A.2 * opN B.2) := by
  obtain ⟨X, M⟩ := A; obtain ⟨Y, N⟩ := B
  have h0 : 0 ≤ opN M * opN N := mul_nonneg (opN_nonneg M) (opN_nonneg N)
  show opN (if Disjoint X Y then (0 : M1 s) else M * N - N * M) ≤ 2 * (opN M * opN N)
  by_cases h : Disjoint X Y
  · rw [if_pos h, opN_zero']; linarith
  · rw [if_neg h]
    have a := opN_mul M N; have b := opN_mul N M; have c := opN_sub (M * N) (N * M); rw [mul_comm (opN N)] at b; linarith
lemma br_zero {A B : As s} (h : B.2 = 0) : (FH.PA.br s A B).2 = 0 := by unfold FH.PA.br; dsimp only; rw [h]; simp
lemma br_nz {A B : As s} (h : (FH.PA.br s A B).2 ≠ 0) : A.2 ≠ 0 ∧ B.2 ≠ 0 ∧ ¬ Disjoint A.1 B.1 := by
  refine ⟨fun k => h ?_, fun k => h (br_zero k), fun k => h ?_⟩
  · unfold FH.PA.br; dsimp only; rw [k]; simp
  · unfold FH.PA.br; dsimp only; rw [if_pos k]
lemma fo_card (h : ∀ j, (F j).1.card ≤ k) : ∀ (l : List J) (B : As s), (fo F l B).1.card ≤ B.1.card + k * l.length
  | [], B => by simp [fo]
  | j :: l, B => by
    have := fo_card h l (FH.PA.br s (F j) B)
    have u : (FH.PA.br s (F j) B).1.card ≤ (F j).1.card + B.1.card := Finset.card_union_le _ _
    have := h j
    show (fo F l (FH.PA.br s (F j) B)).1.card ≤ _
    rw [List.length_cons, Nat.mul_succ]; omega
lemma fo_zero : ∀ (l : List J) (B : As s), B.2 = 0 → (fo F l B).2 = 0
  | [], B, h => h
  | j :: l, B, h => fo_zero l _ (br_zero h)
/-- **sum over words** -/
lemma fold_sum (h : St F k c r σ) (hσ : 0 ≤ σ) : ∀ (n : ℕ) (B : As s), ∑ l ∈ Ln J n, opN (fo F l B).2 ≤ opN B.2 * pdT k c σ 1 B.1.card n
  | 0, B => by unfold Ln pdT; simp [fo]
  | n+1, B => by
    rw [sum_Ln, pdT_succ]
    obtain ⟨N, hN, hN'⟩ := h.cnt B.1
    have b0 := opN_nonneg B.2
    have p0 := pdT_nn (k := k) (c := c) (ρ := 1) hσ le_rfl (B.1.card + k) n
    have st : ∀ j, ∑ l ∈ Ln J n, opN (fo F (j :: l) B).2 ≤ if j ∈ N then 2 * (σ * opN B.2) * pdT k c σ 1 (B.1.card + k) n else 0 := fun j => by
      have e := fold_sum h hσ n (FH.PA.br s (F j) B)
      have e : ∑ l ∈ Ln J n, opN (fo F (j :: l) B).2 ≤ _ := e
      have u : (FH.PA.br s (F j) B).1.card ≤ B.1.card + k := (Finset.card_union_le _ _).trans (by have := h.card j; omega)
      split_ifs with hj
      · refine e.trans (mul_le_mul ((br_nrm _ _).trans ?_) (pdT_mono hσ le_rfl u n) (pdT_nn hσ le_rfl _ _) (by positivity))
        have := mul_le_mul_of_nonneg_right (h.nrm j) b0; linarith
      · have z : (FH.PA.br s (F j) B).2 = 0 := by by_contra k; have := br_nz k; exact hj (hN' j this.1 this.2.2)
        rw [z, opN_zero', zero_mul] at e; exact e
    refine (Finset.sum_le_sum fun j _ => st j).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hN2 : (N.card : ℝ) ≤ c * B.1.card := by exact_mod_cast hN
    calc _ ≤ (c * B.1.card : ℝ) * (2 * (σ * opN B.2) * pdT k c σ 1 (B.1.card + k) n) := mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = _ := by rw [one_pow]; ring
/-- **place of the start** -/
lemma fold_loc (h : St F k c r σ) : ∀ (l : List J) (B : As s), (fo F l B).2 ≠ 0 → ∀ (Y : Finset s.V), ∀ x ∈ (fo F l B).1, x ∈ Y → ∃ y ∈ B.1, y ∈ nb^[r * l.length] Y
  | [], B, _, Y, x, hx, hY => ⟨x, hx, by simpa using hY⟩
  | j :: l, B, h0, Y, x, hx, hY => by
    obtain ⟨y, hy, hy'⟩ := fold_loc h l (FH.PA.br s (F j) B) h0 Y x hx hY
    have nz := br_nz (fun k => h0 (fo_zero l _ k))
    have e : r * (j :: l).length = r + r * l.length := by rw [List.length_cons]; ring
    rw [e, Function.iterate_add_apply]
    rcases Finset.mem_union.1 hy with m | m
    · obtain ⟨z, z1, z2⟩ := Finset.not_disjoint_iff.1 nz.2.2
      exact ⟨z, z2, h.loc j nz.1 y m z z1 _ hy'⟩
    · exact ⟨y, m, nbn_sub _ _ hy'⟩
end fold
/-! ## hops -/
/-- norm of a hop -/
def aN (D : Local) : ℝ := ∑ i : ZMod 4, ∑ j : ZMod 4, ‖(Tm D.r i j : ℂ)‖
lemma aN0 (D : Local) : 0 ≤ aN D := by unfold aN; positivity
lemma Wh_le (a : At s) : opN (Wh D s a) ≤ aN D := by
  unfold Wh aN
  refine (opN_neg _).trans ((opN_sum _ _).trans (Finset.sum_le_sum fun i _ => (opN_sum _ _).trans (Finset.sum_le_sum fun j _ => (opN_smul' _ _).trans ?_)))
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  have h := hop_le (ord_inj s) (bfs a.1) (bsn a.1) (i, a.2.1) (j, a.2.1)
  dsimp only; split_ifs
  · exact h
  · exact (opN_star_le _).trans h
lemma XA_g (a : At s) : XA s a = gs2 bfs bsn a.1 := rfl
/-- hops that touch a set -/
def tA (Y : Finset s.V) : Finset (At s) := Edg bfs bsn Y ×ˢ Finset.univ
include hG in
lemma tA_card (Y : Finset s.V) : (tA Y).card ≤ 16 * Y.card := by
  unfold tA; rw [Finset.card_product]
  have := Edg_c hG Y; have e : (Finset.univ : Finset (Bool × Bool)).card = 4 := rfl
  rw [e]; omega
lemma mem_tA {a : At s} {Y : Finset s.V} (h : ¬ Disjoint (XA s a) Y) : a ∈ tA Y := by
  unfold tA; refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
  by_contra k; exact h (Edg_dj k)
lemma XA_nb {a : At s} {y y' : s.V} (h : y ∈ XA s a) (h' : y' ∈ XA s a) {Y : Finset s.V} (hy : y ∈ Y) : y' ∈ nb Y := by
  have t : a ∈ tA Y := mem_tA (Finset.not_disjoint_iff.2 ⟨y, h, hy⟩)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a.1, (Finset.mem_product.1 t).1, h'⟩)
include hD hG in
lemma st1 : St (fun a : At s => (XA s a, SA D s a)) 2 16 1 (112 * aN D) where
  card a := g2c a.1
  nrm a := (SX_le hD _ _).trans (mul_le_mul_of_nonneg_left (Wh_le a) (by norm_num))
  cnt Y := ⟨tA Y, tA_card hG Y, fun a _ h => mem_tA h⟩
  loc a _ y hy y' hy' Y hY := XA_nb hy hy' hY
/-- norm of `A₂` -/
def aA (D : Local) : ℝ := 2 * (112 * aN D * (2 * aN D))
lemma aA0 (D : Local) : 0 ≤ aA D := by have := aN0 D; unfold aA; positivity
include hD in
lemma Bh_le (a : At s) (z : ℂ) (hz : ‖z‖ ≤ 1) : opN (Wh D s a - z • D.offX (XA s a) (Wh D s a)) ≤ 3 * aN D := by
  have w := Wh_le (D := D) a; have o := offX_le hD (X := XA s a) (Wh D s a)
  have n := opN_nonneg (D.offX (XA s a) (Wh D s a))
  refine (opN_sub _ _).trans ?_
  have := (opN_smul' z (D.offX (XA s a) (Wh D s a))).trans (mul_le_of_le_one_left n hz); linarith
include hD in
lemma A2_le (p : At s × At s) : opN (A2h D s p.1 p.2).2 ≤ aA D := by
  have a0 := aN0 D
  refine (br_nrm _ _).trans ?_
  have x : opN (SA D s p.1) ≤ 112 * aN D := (SX_le hD _ _).trans (mul_le_mul_of_nonneg_left (Wh_le _) (by norm_num))
  have y : opN (Wh D s p.2 - (1/2:ℂ) • D.offX (XA s p.2) (Wh D s p.2)) ≤ 2 * aN D := by
    have w := Wh_le (D := D) p.2; have o := offX_le hD (X := XA s p.2) (Wh D s p.2)
    refine (opN_sub _ _).trans ?_
    have := opN_smul' (1/2:ℂ) (D.offX (XA s p.2) (Wh D s p.2)); rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at this; linarith
  unfold aA
  exact mul_le_mul_of_nonneg_left (mul_le_mul x y (opN_nonneg _) (by positivity)) (by norm_num)
instance : DecidableEq (At s × At s) := Classical.decEq _
/-- pairs of hops that touch each other and a set -/
def tP (Y : Finset s.V) : Finset (At s × At s) := (tA Y).biUnion fun a => ((tA (XA s a)).image fun a' => (a, a')) ∪ ((tA (XA s a)).image fun a' => (a', a))
include hG in
lemma tP_card (Y : Finset s.V) : (tP Y).card ≤ 1024 * Y.card := by
  have h : (tP Y).card ≤ (tA Y).card * 64 := Finset.card_biUnion_le_card_mul _ _ _ fun a _ => by
    have c := tA_card hG (XA s a); have d : (XA s a).card ≤ 2 := g2c a.1
    have u := Finset.card_union_le ((tA (XA s a)).image fun a' => (a, a')) ((tA (XA s a)).image fun a' => (a', a))
    have i1 := Finset.card_image_le (s := tA (XA s a)) (f := fun a' => (a, a')); have i2 := Finset.card_image_le (s := tA (XA s a)) (f := fun a' => (a', a))
    omega
  have := tA_card hG Y; omega
lemma A2_tch {p : At s × At s} (h : (A2h D s p.1 p.2).2 ≠ 0) : ¬ Disjoint (XA s p.1) (XA s p.2) := (br_nz h).2.2
lemma mem_tP {p : At s × At s} (h : (A2h D s p.1 p.2).2 ≠ 0) {Y : Finset s.V} (hY : ¬ Disjoint (A2h D s p.1 p.2).1 Y) : p ∈ tP Y := by
  have t := A2_tch h
  obtain ⟨y, y1, y2⟩ := Finset.not_disjoint_iff.1 hY
  rcases Finset.mem_union.1 y1 with m | m
  · exact Finset.mem_biUnion.2 ⟨p.1, mem_tA (Finset.not_disjoint_iff.2 ⟨y, m, y2⟩), Finset.mem_union_left _ (Finset.mem_image.2 ⟨p.2, mem_tA fun d => t d.symm, rfl⟩)⟩
  · exact Finset.mem_biUnion.2 ⟨p.2, mem_tA (Finset.not_disjoint_iff.2 ⟨y, m, y2⟩), Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, mem_tA t, rfl⟩)⟩
lemma S2_nz {p : At s × At s} (h : (S2h D s p).2 ≠ 0) : (A2h D s p.1 p.2).2 ≠ 0 := fun k => h (by
  show D.SX (ord s) _ (A2h D s p.1 p.2).2 = 0; rw [k]; exact FH.PB.SX_zero _)
lemma A2_card (p : At s × At s) : (A2h D s p.1 p.2).1.card ≤ 4 := (Finset.card_union_le _ _).trans (by have a : (XA s p.1).card ≤ 2 := g2c p.1.1; have c : (XA s p.2).card ≤ 2 := g2c p.2.1; exact Nat.add_le_add a c)
include hD hG in
lemma st2 : St (S2h D s) 4 1024 2 (112 * aA D) where
  card p := A2_card p
  nrm p := (SX_le hD _ _).trans (mul_le_mul_of_nonneg_left (A2_le hD p) (by norm_num))
  cnt Y := ⟨tP Y, tP_card hG Y, fun p h h' => mem_tP (S2_nz h) h'⟩
  loc p h y hy y' hy' Y hY := by
    have t := A2_tch (S2_nz h)
    obtain ⟨z, z1, z2⟩ := Finset.not_disjoint_iff.1 t
    show y' ∈ nb (nb Y)
    rcases Finset.mem_union.1 hy with m | m <;> rcases Finset.mem_union.1 hy' with m' | m'
    · exact nb_sub _ (XA_nb m m' hY)
    · exact XA_nb z2 m' (XA_nb m z1 hY)
    · exact XA_nb z1 m' (XA_nb m z2 hY)
    · exact nb_sub _ (XA_nb m m' hY)
/-! ## the series -/
lemma twl (A : M1 s) : opN (two A) ≤ 2 * opN A := by
  unfold two; have a := opN_add (l1 A) (l2 A); have b : opN (l1 A) ≤ opN A := opN_kl A; have c : opN (l2 A) ≤ opN A := opN_kr A; linarith
/-- constant of the series -/
def MM0 (D : Local) : ℝ := 1 + 768 * aN D + 4608 * (112 * aN D) + 1327104 * (112 * aA D) + 32768 * aA D
lemma MM1 (D : Local) : 1 ≤ MM0 D := by have := aN0 D; have := aA0 D; unfold MM0; nlinarith
include hD hG in
lemma nst_sum (B : As s) (p q : ℕ) : ∑ l1 ∈ Ln (At s) p, ∑ l2 ∈ Ln (At s × At s) q, opN (nst D s B l1 l2).2 ≤
    opN B.2 * pdT 2 16 (112 * aN D) 1 B.1.card p * pdT 4 1024 (112 * aA D) 1 (B.1.card + 2 * p) q := by
  have a0 := aN0 D; have a1 := aA0 D
  have h1 := st1 hD hG; have h2 := st2 hD hG
  have p0 := pdT_nn (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl (B.1.card + 2 * p) q
  calc _ ≤ ∑ l1 ∈ Ln (At s) p, opN (fo (fun a : At s => (XA s a, SA D s a)) l1 B).2 * pdT 4 1024 (112 * aA D) 1 (B.1.card + 2 * p) q := by
        refine Finset.sum_le_sum fun l hl => (fold_sum h2 (by positivity) q (fo (fun a : At s => (XA s a, SA D s a)) l B)).trans ?_
        refine mul_le_mul_of_nonneg_left (pdT_mono (by positivity) le_rfl ?_ q) (opN_nonneg _)
        have := fo_card h1.card l B; rwa [len_Ln p l hl] at this
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (fold_sum h1 (by positivity) p B) p0
include hD hG in
lemma nst_loc (B : As s) (l1 : List (At s)) (l2 : List (At s × At s)) (h : (nst D s B l1 l2).2 ≠ 0) {x : s.V} (hx : x ∈ (nst D s B l1 l2).1) :
    ∃ y ∈ B.1, y ∈ nb^[l1.length + 2 * l2.length] {x} := by
  obtain ⟨y, y1, y2⟩ := fold_loc (st2 hD hG) l2 (fo (fun a : At s => (XA s a, SA D s a)) l1 B) h {x} x hx (Finset.mem_singleton_self _)
  have nz : (fo (fun a : At s => (XA s a, SA D s a)) l1 B).2 ≠ 0 := fun k => h (fo_zero (F := S2h D s) l2 _ k)
  obtain ⟨z, z1, z2⟩ := fold_loc (st1 hD hG) l1 B nz _ y y1 y2
  exact ⟨z, z1, by rw [Function.iterate_add_apply]; rwa [one_mul] at z2⟩
lemma fact_split (p q : ℕ) (x y : ℝ) : (((p ! * q ! : ℕ) : ℝ))⁻¹ * (x * y) = ((p ! : ℝ)⁻¹ * x) * ((q ! : ℝ)⁻¹ * y) := by push_cast; rw [mul_inv]; ring
/-- start of the first series -/
def B1 (D : Local) (a : At s) (p : ℕ) : As s := (XA s a, Wh D s a - ((p + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a))
include hD hG in
lemma s1_sum (a : At s) (p q : ℕ) : ∑ l1 ∈ Ln (At s) p, ∑ l2 ∈ Ln (At s × At s) q, opN (ser1 D s a l1 l2).2 ≤ 3 * aN D * (2 ^ 2 * (4 * (112 * aN D) * 16 * 2) ^ p) * (2 ^ (2 + 2 * p) * (4 * (112 * aA D) * 1024 * 4) ^ q) := by
  have a0 := aN0 D; have a1 := aA0 D
  have hB : opN (B1 D a p).2 ≤ 3 * aN D := Bh_le hD a _ (by rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]))
  have e : ∀ l1 ∈ Ln (At s) p, ∀ l2 ∈ Ln (At s × At s) q, opN (ser1 D s a l1 l2).2 ≤ ((p ! * q ! : ℕ) : ℝ)⁻¹ * opN (nst D s (B1 D a p) l1 l2).2 := fun l1 h1 l2 h2 => by
    have e1 := len_Ln p l1 h1; have e2 := len_Ln q l2 h2
    subst e1; subst e2
    refine (opN_smul' _ _).trans (le_of_eq ?_); rw [norm_inv, Complex.norm_natCast]; rfl
  have c2 : (B1 D a p).1.card ≤ 2 := g2c a.1
  have f0 : (0:ℝ) ≤ ((p ! * q ! : ℕ) : ℝ)⁻¹ := by positivity
  have P1 := pdT_mono (k := 2) (c := 16) (σ := 112 * aN D) (ρ := 1) (by positivity) le_rfl c2 p
  have P2 := pdT_mono (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl (Nat.add_le_add_right c2 (2 * p)) q
  have N1 := pdT_nn (k := 2) (c := 16) (σ := 112 * aN D) (ρ := 1) (by positivity) le_rfl (B1 D a p).1.card p
  have N1' := pdT_nn (k := 2) (c := 16) (σ := 112 * aN D) (ρ := 1) (by positivity) le_rfl 2 p
  have N2 := pdT_nn (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl ((B1 D a p).1.card + 2 * p) q
  have N2' := pdT_nn (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl (2 + 2 * p) q
  have L1 := pdT_le (k := 2) (c := 16) (σ := 112 * aN D) (ρ := 1) (by positivity) le_rfl (by norm_num) 2 p
  have L2 := pdT_le (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl (by norm_num) (2 + 2 * p) q
  rw [one_pow, mul_one] at L1 L2; push_cast at L1 L2
  calc _ ≤ ∑ l1 ∈ Ln (At s) p, ∑ l2 ∈ Ln (At s × At s) q, ((p ! * q ! : ℕ) : ℝ)⁻¹ * opN (nst D s (B1 D a p) l1 l2).2 := Finset.sum_le_sum fun l1 h1 => Finset.sum_le_sum fun l2 h2 => e l1 h1 l2 h2
    _ = ((p ! * q ! : ℕ) : ℝ)⁻¹ * ∑ l1 ∈ Ln (At s) p, ∑ l2 ∈ Ln (At s × At s) q, opN (nst D s (B1 D a p) l1 l2).2 := by simp only [Finset.mul_sum]
    _ ≤ ((p ! * q ! : ℕ) : ℝ)⁻¹ * (3 * aN D * (pdT 2 16 (112 * aN D) 1 2 p * pdT 4 1024 (112 * aA D) 1 (2 + 2 * p) q)) := by
        refine mul_le_mul_of_nonneg_left ((nst_sum hD hG _ p q).trans ?_) f0
        rw [mul_assoc]
        exact mul_le_mul hB (mul_le_mul P1 P2 N2 N1') (mul_nonneg N1 N2) (by positivity)
    _ = 3 * aN D * (((p ! : ℝ)⁻¹ * pdT 2 16 (112 * aN D) 1 2 p) * ((q ! : ℝ)⁻¹ * pdT 4 1024 (112 * aA D) 1 (2 + 2 * p) q)) := by rw [← fact_split]; ring
    _ ≤ 3 * aN D * ((2 ^ 2 * (4 * (112 * aN D) * 16 * 2) ^ p) * (2 ^ (2 + 2 * p) * (4 * (112 * aA D) * 1024 * 4) ^ q)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul L1 L2 (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
include hD hG in
lemma s2_sum (p : At s × At s) (q : ℕ) : ∑ l2 ∈ Ln (At s × At s) q, opN (ser2 D s p l2).2 ≤ 2 * aA D * (2 ^ 4 * (4 * (112 * aA D) * 1024 * 4) ^ q) := by
  have a1 := aA0 D
  set B : As s := ((A2h D s p.1 p.2).1, D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2) with hBd
  have hB : opN B.2 ≤ 2 * aA D := (offX_le hD (X := (A2h D s p.1 p.2).1) (A2h D s p.1 p.2).2).trans (mul_le_mul_of_nonneg_left (A2_le hD p) (by norm_num))
  have e : ∀ l2 ∈ Ln (At s × At s) q, opN (ser2 D s p l2).2 ≤ (q ! : ℝ)⁻¹ * opN (fo (S2h D s) l2 B).2 := fun l2 h2 => by
    have e2 := len_Ln q l2 h2; subst e2
    refine (opN_smul' _ _).trans (mul_le_mul_of_nonneg_right ?_ (opN_nonneg _))
    rw [norm_neg, norm_inv, Complex.norm_natCast]
    exact inv_anti₀ (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_le (Nat.le_succ _))
  have L2 := pdT_le (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl (by norm_num) 4 q
  rw [one_pow, mul_one] at L2; push_cast at L2
  have P2 := pdT_mono (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl (A2_card (D := D) p) q
  have N2 := pdT_nn (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl B.1.card q
  have N3 := pdT_nn (k := 4) (c := 1024) (σ := 112 * aA D) (ρ := 1) (by positivity) le_rfl 4 q
  calc _ ≤ ∑ l2 ∈ Ln (At s × At s) q, (q ! : ℝ)⁻¹ * opN (fo (S2h D s) l2 B).2 := Finset.sum_le_sum e
    _ ≤ (q ! : ℝ)⁻¹ * (2 * aA D * pdT 4 1024 (112 * aA D) 1 4 q) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((fold_sum (st2 hD hG) (by positivity) q B).trans (mul_le_mul hB P2 N2 (by positivity))) (by positivity)
    _ = 2 * aA D * ((q ! : ℝ)⁻¹ * pdT 4 1024 (112 * aA D) 1 4 q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left L2 (by positivity)
/-- inner operator of a series letter -/
def inn (D : Local) : Lt s → M1 s
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (ser1 D s p.1 p.2.1 p.2.2).2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => (ser2 D s p.1 p.2).2
  | _ => 0
include hD hG in
/-- **series letters of degree `n` at a site** -/
lemma inn_sum (n : ℕ) (x : s.V) (I : Finset (Lt s)) (h : ∀ l ∈ I, x ∈ l.X D) (hn : ∀ l ∈ I, l.deg = n) : ∑ l ∈ I, opN (inn D l) ≤ (8 * MM0 D ^ 2) ^ n := by
  classical
  have a0 := aN0 D; have a1 := aA0 D; have m1 := MM1 D
  have f1 : ∀ l : Lt s, 0 ≤ opN (inn D l) := fun l => opN_nonneg _
  let I1 := I.filter fun l => ∃ p, l = .inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))
  let I2 := I.filter fun l => ¬ ∃ p, l = .inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))
  let T1 : Finset (Σ pq : ℕ × ℕ, At s × List (At s) × List (At s × At s)) := (Finset.range n ×ˢ Finset.range n).sigma fun pq => tA (nb^[pq.1 + 2 * pq.2] {x}) ×ˢ Ln (At s) pq.1 ×ˢ Ln (At s × At s) pq.2
  let T2 : Finset (Σ q : ℕ, (At s × At s) × List (At s × At s)) := (Finset.range n).sigma fun q => tP (nb^[2 * q] {x}) ×ˢ Ln (At s × At s) q
  have c1 := cover I1 T1 (fun t => (.inr (.inr (.inr (.inr (.inr (.inr (.inl t.2)))))) : Lt s)) (fun l => opN (inn D l)) f1 fun l hl hz => by
    obtain ⟨hI, ⟨⟨a, l1, l2⟩, rfl⟩⟩ := Finset.mem_filter.1 hl
    have dg : l1.length + 2 * l2.length + 1 = n := hn _ hI
    have nz : (nst D s (B1 D a l1.length) l1 l2).2 ≠ 0 := fun k => hz (by
      show opN ((_ : ℂ) • (nst D s (B1 D a l1.length) l1 l2).2) = 0; rw [k, smul_zero, opN_zero'])
    obtain ⟨y, y1, y2⟩ := nst_loc hD hG _ l1 l2 nz (h _ hI)
    exact ⟨⟨(l1.length, l2.length), a, l1, l2⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega), Finset.mem_range.2 (by dsimp only; omega)⟩,
      Finset.mem_product.2 ⟨mem_tA (Finset.not_disjoint_iff.2 ⟨y, y1, y2⟩), Finset.mem_product.2 ⟨mem_Ln _, mem_Ln _⟩⟩⟩, rfl⟩
  have c2 := cover I2 T2 (fun t => (.inr (.inr (.inr (.inr (.inr (.inr (.inr t.2)))))) : Lt s)) (fun l => opN (inn D l)) f1 fun l hl hz => by
    obtain ⟨hI, hne⟩ := Finset.mem_filter.1 hl
    rcases l with a | a | a | a | a | a | a | ⟨p, l2⟩
    iterate 6 · exact absurd (opN_zero' (n := s.V → Loc)) hz
    · exact absurd ⟨a, rfl⟩ hne
    · have dg : 2 * (l2.length + 1) = n := hn _ hI
      have nz : (fo (S2h D s) l2 ((A2h D s p.1 p.2).1, D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2)).2 ≠ 0 := fun k => hz (by
        show opN ((_ : ℂ) • (fo (S2h D s) l2 ((A2h D s p.1 p.2).1, D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2)).2) = 0; rw [k, smul_zero, opN_zero'])
      have nA : (A2h D s p.1 p.2).2 ≠ 0 := fun k => nz (fo_zero _ _ (by show D.offX _ (A2h D s p.1 p.2).2 = 0; rw [k]; exact FH.PB.offX_zero _))
      obtain ⟨y, y1, y2⟩ := fold_loc (st2 hD hG) l2 _ nz {x} x (h _ hI) (Finset.mem_singleton_self _)
      exact ⟨⟨l2.length, p, l2⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega), Finset.mem_product.2 ⟨mem_tP nA (Finset.not_disjoint_iff.2 ⟨y, y1, y2⟩), mem_Ln _⟩⟩, rfl⟩
  have ncd : ∀ m : ℕ, ((nb^[m] {x} : Finset s.V).card : ℝ) ≤ 9 ^ m := fun m => by have := nbn_card hG m {x}; rw [Finset.card_singleton, mul_one] at this; exact_mod_cast this
  set M := MM0 D with hM
  have d1 : ∑ t ∈ T1, opN (inn D (.inr (.inr (.inr (.inr (.inr (.inr (.inl t.2)))))) : Lt s)) ≤ (n * n : ℝ) * M ^ (2 * n) := by
    rw [Finset.sum_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (M ^ (2 * n)) fun pq hpq => ?_).trans (by rw [Finset.card_product, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl)
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
    have hp := Finset.mem_range.1 hp; have hq := Finset.mem_range.1 hq
    obtain ⟨p, q⟩ := pq
    rw [Finset.sum_product]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => by rw [Finset.sum_product]; exact s1_sum hD hG a p q).trans ?_
    rw [nsmul_eq_mul]
    have k : ((tA (nb^[p + 2 * q] {x} : Finset s.V)).card : ℝ) ≤ 16 * 9 ^ (p + 2 * q) := by
      have : ((tA (nb^[p + 2 * q] {x} : Finset s.V)).card : ℝ) ≤ 16 * (nb^[p + 2 * q] {x} : Finset s.V).card := by exact_mod_cast tA_card hG _
      linarith [ncd (p + 2 * q)]
    have u1 : 768 * aN D ≤ M := by rw [hM]; unfold MM0; nlinarith
    have u2 : 4608 * (112 * aN D) ≤ M := by rw [hM]; unfold MM0; nlinarith
    have u3 : 1327104 * (112 * aA D) ≤ M := by rw [hM]; unfold MM0; nlinarith
    calc _ ≤ (16 * 9 ^ (p + 2 * q)) * (3 * aN D * (2 ^ 2 * (4 * (112 * aN D) * 16 * 2) ^ p) * (2 ^ (2 + 2 * p) * (4 * (112 * aA D) * 1024 * 4) ^ q)) := mul_le_mul_of_nonneg_right k (by positivity)
      _ = (768 * aN D) * (4608 * (112 * aN D)) ^ p * (1327104 * (112 * aA D)) ^ q := by
          rw [show (4608 * (112 * aN D) : ℝ) = 9 * 4 * (4 * (112 * aN D) * 16 * 2) by ring, show (1327104 * (112 * aA D) : ℝ) = 9 ^ 2 * (4 * (112 * aA D) * 1024 * 4) by ring]
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ M * M ^ p * M ^ q := by gcongr
      _ = M ^ (1 + p + q) := by rw [pow_add, pow_add, pow_one]
      _ ≤ _ := pow_le_pow_right₀ m1 (by omega)
  have d2 : ∑ t ∈ T2, opN (inn D (.inr (.inr (.inr (.inr (.inr (.inr (.inr t.2)))))) : Lt s)) ≤ (n : ℝ) * M ^ (2 * n) := by
    rw [Finset.sum_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (M ^ (2 * n)) fun q hq => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
    have hq := Finset.mem_range.1 hq
    rw [Finset.sum_product]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => s2_sum hD hG a q).trans ?_
    rw [nsmul_eq_mul]
    have k : ((tP (nb^[2 * q] {x} : Finset s.V)).card : ℝ) ≤ 1024 * 9 ^ (2 * q) := by
      have : ((tP (nb^[2 * q] {x} : Finset s.V)).card : ℝ) ≤ 1024 * (nb^[2 * q] {x} : Finset s.V).card := by exact_mod_cast tP_card hG _
      linarith [ncd (2 * q)]
    have u1 : 32768 * aA D ≤ M := by rw [hM]; unfold MM0; nlinarith
    have u3 : 1327104 * (112 * aA D) ≤ M := by rw [hM]; unfold MM0; nlinarith
    calc _ ≤ (1024 * 9 ^ (2 * q)) * (2 * aA D * (2 ^ 4 * (4 * (112 * aA D) * 1024 * 4) ^ q)) := mul_le_mul_of_nonneg_right k (by positivity)
      _ = (32768 * aA D) * (1327104 * (112 * aA D)) ^ q := by
          rw [show (1327104 * (112 * aA D) : ℝ) = 9 ^ 2 * (4 * (112 * aA D) * 1024 * 4) by ring]
          simp only [mul_pow, pow_mul]; ring
      _ ≤ M * M ^ q := by gcongr
      _ = M ^ (1 + q) := by rw [pow_add, pow_one]
      _ ≤ _ := pow_le_pow_right₀ m1 (by omega)
  have sp : ∑ l ∈ I, opN (inn D l) = ∑ l ∈ I1, opN (inn D l) + ∑ l ∈ I2, opN (inn D l) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have n2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have P : 0 ≤ M ^ (2 * n) := by positivity
  have nn : (n * n + n : ℝ) ≤ 8 ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have e : (8:ℝ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
    have t : (2:ℝ) ≤ 2 ^ n := by calc (2:ℝ) = 2 ^ 1 := by norm_num
                                  _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have w := mul_le_mul n2 n2 n0 (by positivity)
    have w2 : (2:ℝ) ^ n ≤ 2 ^ n * 2 ^ n := by nlinarith
    rw [e]; nlinarith [mul_nonneg (sub_nonneg.2 t) (by positivity : (0:ℝ) ≤ 2 ^ n * 2 ^ n)]
  calc _ ≤ (n * n + n : ℝ) * M ^ (2 * n) := by rw [sp]; linarith [c1.trans d1, c2.trans d2]
    _ ≤ 8 ^ n * M ^ (2 * n) := mul_le_mul_of_nonneg_right nn P
    _ = _ := by rw [mul_pow, pow_mul]
end S
end FH.PC
#print axioms FH.PC.inn_sum
