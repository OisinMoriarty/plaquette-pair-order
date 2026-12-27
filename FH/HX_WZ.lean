/-
FH.HX_WZ: divisions of a box that are products of divisions of the axes: `Dv`, the seam sites, the counts (seam area), and the bound of the kernel by the product of the suprema (`cut_prod`). No axioms, no `sorry`.
-/
import FH.HX_WY
import FH.GR_Grid
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
/-- division of an integer interval -/
structure AxZ {α : Type} (J : Finset α) (lo : α → ℤ) (l : α → ℕ) (x : ℤ) (L : ℕ) : Prop where
  sub : ∀ i ∈ J, x ≤ lo i ∧ lo i + l i ≤ x + L
  cov : ∀ z, x ≤ z → z < x + L → ∃ i ∈ J, lo i ≤ z ∧ z < lo i + l i
  dis : ∀ i ∈ J, ∀ j ∈ J, ∀ z, lo i ≤ z → z < lo i + l i → lo j ≤ z → z < lo j + l j → i = j
  sum : ∑ i ∈ J, l i = L
/-- division of a time interval, up to finitely many times -/
structure AxR {α : Type} (J : Finset α) (lo l : α → ℝ) (x L : ℝ) (S : Set ℝ) : Prop where
  sub : ∀ i ∈ J, x ≤ lo i ∧ lo i + l i ≤ x + L
  cov : ∀ z, x < z → z < x + L → z ∉ S → ∃ i ∈ J, lo i < z ∧ z < lo i + l i
  dis : ∀ i ∈ J, ∀ j ∈ J, ∀ z, lo i < z → z < lo i + l i → lo j < z → z < lo j + l j → i = j
  sum : ∑ i ∈ J, l i = L
  cnt : S.Finite
  one : ∀ i ∈ J, 1 ≤ l i
variable {α β γ : Type} {J1 : Finset α} {J2 : Finset β} {J3 : Finset γ} {lo1 : α → ℤ} {l1 : α → ℕ} {lo2 : β → ℤ} {l2 : β → ℕ} {lo3 l3 : γ → ℝ} {S : Set ℝ} {Q : Box} {B : α × β × γ → Box}
/-- the boxes are the products -/
def IsP (B : α × β × γ → Box) (J1 : Finset α) (J2 : Finset β) (J3 : Finset γ) (lo1 : α → ℤ) (l1 : α → ℕ) (lo2 : β → ℤ) (l2 : β → ℕ) (lo3 l3 : γ → ℝ) : Prop :=
  ∀ i ∈ J1 ×ˢ (J2 ×ˢ J3), (B i).x1 = lo1 i.1 ∧ (B i).L1 = l1 i.1 ∧ (B i).x2 = lo2 i.2.1 ∧ (B i).L2 = l2 i.2.1 ∧ (B i).t0 = lo3 i.2.2 ∧ (B i).len = l3 i.2.2
theorem sum3' (s : Finset α) (t : Finset β) (u : Finset γ) (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) : ∑ i ∈ s ×ˢ (t ×ˢ u), f i.1 * g i.2.1 * h i.2.2 = (∑ r ∈ s, f r) * (∑ r ∈ t, g r) * ∑ r ∈ u, h r := by
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
section
variable (h1 : AxZ J1 lo1 l1 Q.x1 Q.L1) (h2 : AxZ J2 lo2 l2 Q.x2 Q.L2) (h3 : AxR J3 lo3 l3 Q.t0 Q.len S) (hB : IsP B J1 J2 J3 lo1 l1 lo2 l2 lo3 l3)
theorem mem_s {B : Box} {x : Site} : x ∈ B.sites ↔ (B.x1 ≤ x.1 ∧ x.1 < B.x1 + B.L1) ∧ B.x2 ≤ x.2 ∧ x.2 < B.x2 + B.L2 := by
  unfold Box.sites; rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
include h1 h2 h3 hB
theorem prod_dv : Dv (J1 ×ˢ (J2 ×ˢ J3)) B Q S where
  sub := fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB i hi
    obtain ⟨m1, m23⟩ := Finset.mem_product.1 hi
    obtain ⟨m2, m3⟩ := Finset.mem_product.1 m23
    have b1 := h1.sub _ m1; have b2 := h2.sub _ m2; have b3 := h3.sub _ m3
    refine ⟨fun x hx => ?_, by rw [a5]; exact b3.1, by unfold Box.t1; rw [a5, a6]; exact b3.2⟩
    rw [mem_s, a1, a2, a3, a4] at hx
    exact mem_s.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  cov := fun x hx t t0 t1 hS => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_s.1 hx
    obtain ⟨i, hi, i1, i2⟩ := h1.cov _ a1 a2
    obtain ⟨j, hj, j1, j2⟩ := h2.cov _ a3 a4
    obtain ⟨k, hk, k1, k2⟩ := h3.cov t t0 t1 hS
    have hm : (i, j, k) ∈ J1 ×ˢ (J2 ×ˢ J3) := Finset.mem_product.2 ⟨hi, Finset.mem_product.2 ⟨hj, hk⟩⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hB _ hm
    refine ⟨(i, j, k), hm, mem_s.2 (by rw [c1, c2, c3, c4]; exact ⟨⟨i1, i2⟩, j1, j2⟩), by rw [c5]; exact k1, by unfold Box.t1; rw [c5, c6]; exact k2⟩
  dis := fun i hi j hj x t a1 a2 a3 a4 => by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hB _ hi
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hB _ hj
    obtain ⟨m1, m23⟩ := Finset.mem_product.1 hi
    obtain ⟨m2, m3⟩ := Finset.mem_product.1 m23
    obtain ⟨n1, n23⟩ := Finset.mem_product.1 hj
    obtain ⟨n2, n3⟩ := Finset.mem_product.1 n23
    rw [mem_s, c1, c2, c3, c4] at a1
    rw [mem_s, d1, d2, d3, d4] at a3
    unfold Box.t1 at a2 a4
    rw [c5, c6] at a2; rw [d5, d6] at a4
    exact Prod.ext (h1.dis _ m1 _ n1 _ a1.1.1 a1.1.2 a3.1.1 a3.1.2) (Prod.ext (h2.dis _ m2 _ n2 _ a1.2.1 a1.2.2 a3.2.1 a3.2.2) (h3.dis _ m3 _ n3 _ a2.1 a2.2 a4.1 a4.2))
  vol := by
    have e : ∀ i ∈ J1 ×ˢ (J2 ×ˢ J3), (B i).vol = (l1 i.1 : ℝ) * (l2 i.2.1 : ℝ) * l3 i.2.2 := fun i hi => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hB _ hi
      unfold Box.vol; rw [c2, c4, c6]
    rw [Finset.sum_congr rfl e, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun r => (l2 r : ℝ)) l3, h3.sum, ← Nat.cast_sum, ← Nat.cast_sum, h1.sum, h2.sum]; rfl
  cnt := h3.cnt
omit h1 h2 h3 hB in
variable (J1 J2 lo1 l1 lo2 l2 Q) in
/-- sites at the seams -/
def Csite [DecidableEq α] [DecidableEq β] : Finset Site :=
  (J1.image fun i => lo1 i + l1 i - 1) ×ˢ Finset.Ico Q.x2 (Q.x2 + Q.L2) ∪ Finset.Ico Q.x1 (Q.x1 + Q.L1) ×ˢ (J2.image fun i => lo2 i + l2 i - 1)
omit h1 h2 h3 hB in
theorem Csite_card [DecidableEq α] [DecidableEq β] : (Csite J1 J2 lo1 l1 lo2 l2 Q).card ≤ J1.card * Q.L2 + J2.card * Q.L1 := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast, Int.toNat_natCast]
  rw [mul_comm Q.L1]
  exact add_le_add (Nat.mul_le_mul_right _ Finset.card_image_le) (Nat.mul_le_mul_right _ Finset.card_image_le)
theorem Csite_ok [DecidableEq α] [DecidableEq β] (t : ℝ) (ev : FreeEvent) (t0 : Q.t0 < t) (t1 : t < Q.t1) (hS : t ∉ S) (ok : ev.ok Q.sites) (hc : Cr (J1 ×ˢ (J2 ×ˢ J3)) B t ev) :
    ev ∈ evs (Csite J1 J2 lo1 l1 lo2 l2 Q) := by
  have D := prod_dv h1 h2 h3 hB
  cases ev with
  | pin x a a' =>
    obtain ⟨i, hi, hx, ht⟩ := D.cov x ok.1 t t0 t1 hS
    exact absurd ⟨by simpa [FreeEvent.units] using hx, ht⟩ (hc i hi)
  | move x o a b a' b' =>
    obtain ⟨i, hi, hx, ht⟩ := D.cov x ok.1 t t0 t1 hS
    have hn : FH.nbr x o ∉ (B i).sites := fun h => hc i hi ⟨by simpa [FreeEvent.units] using ⟨hx, h⟩, ht⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hB _ hi
    have hxQ := mem_s.1 ok.1
    rw [mem_s, c1, c2, c3, c4] at hx hn
    have hm : x ∈ Csite J1 J2 lo1 l1 lo2 l2 Q := by
      unfold Csite
      cases o with
      | true =>
        refine Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨i.1, (Finset.mem_product.1 hi).1, ?_⟩, Finset.mem_Ico.2 hxQ.2⟩)
        simp only [FH.nbr, if_true] at hn; omega
      | false =>
        refine Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_Ico.2 hxQ.1, Finset.mem_image.2 ⟨i.2.1, (Finset.mem_product.1 (Finset.mem_product.1 hi).2).1, ?_⟩⟩)
        simp only [FH.nbr, Bool.false_eq_true, if_false] at hn; omega
    unfold evs
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, o, a, b, a', b'), Finset.mem_product.2 ⟨hm, Finset.mem_univ _⟩, rfl⟩)
/-- the number of boundary cells -/
theorem bd_sum {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) (d3 : Q.len ≤ D) : ((∑ i ∈ J1 ×ˢ (J2 ×ˢ J3), (bdC (B i)).card : ℕ) : ℝ) ≤ 6 * ((J1.card + J2.card + J3.card) * D ^ 2) := by
  have l0 : 0 ≤ Q.len := Q.hlen.le
  have c1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have D0 : 0 ≤ D := c1.trans d1
  have e : ∀ i ∈ J1 ×ˢ (J2 ×ˢ J3), ((bdC (B i)).card : ℝ) ≤ 6 * ((l1 i.1 : ℝ) * (l2 i.2.1 : ℝ) * 1 + (l1 i.1 : ℝ) * 1 * l3 i.2.2 + 1 * (l2 i.2.1 : ℝ) * l3 i.2.2) := fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB _ hi
    refine (bdC_card (by rw [a6]; exact h3.one _ (Finset.mem_product.1 (Finset.mem_product.1 hi).2).2)).trans (le_of_eq ?_)
    unfold FH.B.bArea; rw [a2, a4, a6]; ring
  push_cast
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun r => (l2 r : ℝ)) fun _ => 1, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun _ => 1) l3,
    sum3' J1 J2 J3 (fun _ => 1) (fun r => (l2 r : ℝ)) l3, h3.sum, ← Nat.cast_sum, ← Nat.cast_sum, h1.sum, h2.sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have k1 : (Q.L1 : ℝ) * Q.L2 ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul d1 d2 c2 D0
  have k2 : (Q.L1 : ℝ) * Q.len ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul d1 d3 l0 D0
  have k3 : (Q.L2 : ℝ) * Q.len ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul d2 d3 l0 D0
  have q1 := mul_le_mul_of_nonneg_left k1 (Nat.cast_nonneg (α := ℝ) J3.card)
  have q2 := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α := ℝ) J2.card)
  have q3 := mul_le_mul_of_nonneg_left k3 (Nat.cast_nonneg (α := ℝ) J1.card)
  nlinarith
/-- the number of seam events times the length -/
theorem ev_sum [DecidableEq α] [DecidableEq β] {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) (d3 : Q.len ≤ D) :
    ((evs (Csite J1 J2 lo1 l1 lo2 l2 Q)).card : ℝ) * (Q.t1 - Q.t0) ≤ 528 * ((J1.card + J2.card + J3.card) * D ^ 2) := by
  have l0 : 0 ≤ Q.len := Q.hlen.le
  have c1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have D0 : 0 ≤ D := c1.trans d1
  rw [show Q.t1 - Q.t0 = Q.len by unfold Box.t1; ring]
  have a : ((evs (Csite J1 J2 lo1 l1 lo2 l2 Q)).card : ℝ) ≤ 528 * (J1.card * Q.L2 + J2.card * Q.L1) := by
    have n : (evs (Csite J1 J2 lo1 l1 lo2 l2 Q)).card ≤ 528 * (J1.card * Q.L2 + J2.card * Q.L1) := le_trans (evs_card _) (Nat.mul_le_mul_left 528 Csite_card)
    have n' := (Nat.cast_le (α := ℝ)).2 n
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using n'
  refine (mul_le_mul_of_nonneg_right a l0).trans ?_
  have k2 : (Q.L1 : ℝ) * Q.len ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul d1 d3 l0 D0
  have k3 : (Q.L2 : ℝ) * Q.len ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul d2 d3 l0 D0
  have q2 := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α := ℝ) J2.card)
  have q3 := mul_le_mul_of_nonneg_left k3 (Nat.cast_nonneg (α := ℝ) J1.card)
  have q1 : 0 ≤ (J3.card : ℝ) * D ^ 2 := by positivity
  nlinarith
/-- the words at the seams -/
theorem wd_sum {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) : ((∑ i ∈ J1 ×ˢ (J2 ×ˢ J3), (B i).sites.card : ℕ) : ℝ) ≤ (J1.card + J2.card + J3.card) * D ^ 2 := by
  have c1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have D0 : 0 ≤ D := c1.trans d1
  have e : ∀ i ∈ J1 ×ˢ (J2 ×ˢ J3), ((B i).sites.card : ℝ) = (l1 i.1 : ℝ) * (l2 i.2.1 : ℝ) * 1 := fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB _ hi
    simp [Box.sites, a2, a4]
  push_cast
  rw [Finset.sum_congr rfl e, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun r => (l2 r : ℝ)) fun _ => 1, ← Nat.cast_sum, ← Nat.cast_sum, h1.sum, h2.sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have k1 : (Q.L1 : ℝ) * Q.L2 ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul d1 d2 c2 D0
  have q1 := mul_le_mul_of_nonneg_left k1 (Nat.cast_nonneg (α := ℝ) J3.card)
  have q2 : 0 ≤ (J1.card : ℝ) * D ^ 2 := by positivity
  have q3 : 0 ≤ (J2.card : ℝ) * D ^ 2 := by positivity
  nlinarith
end
theorem pow16 (n : ℕ) : (16 : ℝ≥0∞) ^ n ≤ er (Real.exp (4 * n)) := by
  have h : (16 : ℝ) ≤ Real.exp 4 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine pow_le_pow_left₀ (zero_le _) ?_ n
  rw [show (16 : ℝ≥0∞) = er 16 by simp]; exact ENNReal.ofReal_le_ofReal h
theorem er_exp (x y : ℝ) : er (Real.exp x) * er (Real.exp y) = er (Real.exp (x + y)) := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]
open Classical in
/-- the kernel against the suprema of the pieces, for any division -/
theorem cut_dv {ι : Type} {I : Finset ι} {B : ι → Box} (Dd : Dv I B Q S) (hne : I.Nonempty) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ)
    {e : FHG.ExtM} {lam : Record} (hU : FHG.Unrestr Q lam) (he : FHGR.U.ExtOk e Q lam) {Cs : Finset Site} (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs) :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) + 2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0) + 4 * (∑ i ∈ I, (B i).sites.card : ℕ) + 2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0))) *
      ∏ i ∈ I, SS P g b Φ (B i) := by
  obtain ⟨i0, hi0⟩ := hne
  have hτ := P.hτ
  have hlt : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have H := cut_int (P := P) Dd hi0 g0 g1 hb hΦ hU he (fun _ => 1) (fun n ev => measurable_const) hC
  refine (le_of_eq rfl).trans (H.trans ?_)
  set K := er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) with hK
  set A : ℝ := 2 * P.τ * (evs Cs).card with hA
  set R := ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SS P g b Φ (B i)) with hR
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ evs Cs then er (2 * P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er A := by
    rw [tsum_eq_sum (s := evs Cs) fun ev h => if_neg h, Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul, hA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set T := K * er (Real.exp (A * (Q.t1 - Q.t0))) * R * (16 ^ (B i0).sites.card * SS P g b Φ (B i0)) with hT
  refine le_trans ?_ ((exp_sum κ hlt (by positivity) hκ T).trans ?_)
  · refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e1 => ?_
    refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' Dd.cnt.countable).mono fun s h hs => ?_))
    rw [hT, mul_assoc (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R)]
    refine mul_le_mul' (le_refl (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R)) ?_
    unfold coreF
    by_cases c1 : ∀ i, Kc (B i0) (s i) (e1 i)
    swap; · rw [ind_f c1, zero_mul, zero_mul]; exact zero_le _
    by_cases ok : ∀ i, (e1 i).ok Q.sites
    swap; · rw [ind_f ok, zero_mul, zero_mul, mul_zero, zero_mul]; exact zero_le _
    rw [ind_t c1, ind_t ok, one_mul, one_mul, mul_one, prodL g0, mul_comm]
    refine mul_le_mul' (le_trans (ENNReal.tsum_le_tsum fun c => ?_) (Wd_sum _ _)) (Finset.prod_le_prod' fun i _ => ?_)
    · exact le_iSup₂_of_le (recP (B i0) lam (lst s e1) c.1.1 c.1.2) (recP_unr Dd hi0 hU _ _ _) le_rfl
    · simp only [κ]
      rw [if_pos (hC (s i) (e1 i) (hs.2 i).1 (hs.2 i).2 (h i) (ok i) (Dd.kc hi0 (c1 i)))]
      exact ENNReal.ofReal_le_ofReal (ampL_le (y := (s i, e1 i)) g0 g1 hb (ok i))
  · have r : R * (16 ^ (B i0).sites.card * SS P g b Φ (B i0)) = 16 ^ (∑ i ∈ I, (B i).sites.card) * ∏ i ∈ I, SS P g b Φ (B i) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase I _ hi0, mul_comm]
    rw [hT, mul_assoc _ R, r]
    have p16 := pow16 (∑ i ∈ I, (B i).sites.card)
    calc _ ≤ K * er (Real.exp (A * (Q.t1 - Q.t0))) * (er (Real.exp (4 * (∑ i ∈ I, (B i).sites.card : ℕ))) * ∏ i ∈ I, SS P g b Φ (B i)) * er (Real.exp (A * (Q.t1 - Q.t0))) := by gcongr
      _ = _ := by rw [← er_exp, ← er_exp, ← er_exp]; ring
theorem ce_nn {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) : 0 ≤ ε₀ := by obtain ⟨β, -, b2⟩ := hΦ.norm; simpa using b2 (0, 0) ∅ (by simp)
/-- **the kernel of a box is at most `e^{C · seam area}` times the product of the suprema of the open kernels of the pieces** -/
theorem cut_prod (h1 : AxZ J1 lo1 l1 Q.x1 Q.L1) (h2 : AxZ J2 lo2 l2 Q.x2 Q.L2) (h3 : AxR J3 lo3 l3 Q.t0 Q.len S) (hB : IsP B J1 J2 J3 lo1 l1 lo2 l2 lo3 l3)
    (hne : (J1 ×ˢ (J2 ×ˢ J3)).Nonempty) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM}
    {lam : Record} (hU : FHG.Unrestr Q lam) (he : FHGR.U.ExtOk e Q lam) {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) (d3 : Q.len ≤ D) :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp ((16 + 2112 * P.τ) * ((J1.card + J2.card + J3.card) * D ^ 2))) * ∏ i ∈ J1 ×ˢ (J2 ×ˢ J3), SS P g b Φ (B i) := by
  classical
  refine (cut_dv (prod_dv h1 h2 h3 hB) hne g0 g1 hb hΦ hU he (Csite_ok h1 h2 h3 hB)).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  have hτ := P.hτ
  have n1 := bd_sum h1 h2 h3 hB d1 d2 d3
  have n2 := ev_sum h1 h2 h3 hB d1 d2 d3
  have n3 := wd_sum h1 h2 h3 hB (D := D) d1 d2
  have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hΦ.small).trans n1
  have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 2 * P.τ by positivity)
  rw [← mul_assoc] at m2
  linarith
end FH.HX.Cu
#print axioms FH.HX.Cu.cut_prod
