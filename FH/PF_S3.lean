/-
FH.PF_S3: Lemma C.9 for one stage (`sF`, `sP`: summable coefficients of the old labels, the particles, the clusters, the new labels) and **Step 3 of Theorem C.5 for whole families** (`step3`). No axioms, no `sorry`.
-/
import FH.PF_Ins
import FH.PF_Sn3
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.PB FH.R5 FH.R6 FH.BR Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : Start5 mG ok agree c R₀ j U F)
  (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (hN : ∀ a, (U.sup a).Nonempty) (cut : CutR M g)
  (off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')) (ev : Ev M mG g)
  {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1))
local notation "RR" => c.Rj R₀ j
local notation "VV" => Vpot U F (c.Rj R₀ j) (2 ^ j) j
/-! ## Lemma C.9 -/
section fin
include hM hc th st in
/-- "Σr_i^{3/2} ≤ C V" -/
theorem fsum_le (a : F.ι) : (F.lab a).fsum ≤ Fintype.card M.Cell * RR ^ (3 / 2 : ℝ) := by
  obtain ⟨o, -, -, -, -, hr⟩ := st.lab a
  have r1 := Rj1 hc th.h1 j
  have ne : ∀ i, (M.B ((F.lab a).x i) (16 * (F.lab a).r i)).Nonempty := fun i => (hM.bconn _ _ (by linarith [(hr i).1, hc.pos.2.2.1])).1
  choose z hz using ne
  have iz : Function.Injective z := fun i k h => by
    by_contra hne
    exact Finset.disjoint_left.1 (o.dis i k hne) (hz i) (h ▸ hz k)
  have cd := Fintype.card_le_of_injective z iz
  unfold Label.fsum
  calc _ ≤ ∑ i : (F.lab a).nF, RR ^ (3 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h1 := hc.pos.2.2.1
        have h2 := hc.r.2.2.1
        exact Real.rpow_le_rpow (by linarith [(hr i).1]) ((hr i).2.trans (div_le_self (by linarith) (by linarith))) (by norm_num)
    _ = Fintype.card (F.lab a).nF * RR ^ (3 / 2 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (Real.rpow_nonneg (by linarith) _)
include hM hc th st in
theorem fsum0 (a : F.ι) : 0 ≤ (F.lab a).fsum := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by linarith [((st.lab a).2.2.2.2.2 i).1, hc.pos.2.2.1]) _
include hM hc th st in
theorem book_le (a : F.ι) : (F.lab a).book c.c₀ ≤ (F.lab a).A := mul_le_of_le_one_right (st.lab a).1.A0 (Real.exp_le_one_iff.2 (by have := mul_nonneg hc.c0.1.le (fsum0 hM hc th st a); linarith))
include hM hc th st in
theorem sF : ∑' a, ENNReal.ofReal (F.lab a).A ≠ ⊤ := by
  set Φ := Fintype.card M.Cell * RR ^ (3 / 2 : ℝ)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Fintype.card M.Cell * Real.exp (c.c₀ * Φ))) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have A0 := fun a => (st.lab a).1.A0
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => A0 a]
  refine ENNReal.ofReal_le_ofReal ?_
  have b1 : ∀ a, (F.lab a).A ≤ (F.lab a).book c.c₀ * Real.exp (c.c₀ * Φ) := fun a => by
    unfold Label.book
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (A0 a) (Real.one_le_exp (by have := mul_le_mul_of_nonneg_left (fsum_le hM hc th st a) hc.c0.1.le; linarith))
  have l0 := lam0 hc th.h1 j
  calc _ ≤ ∑ a ∈ T, (F.lab a).book c.c₀ * Real.exp (c.c₀ * Φ) := Finset.sum_le_sum fun a _ => b1 a
    _ = (∑ a ∈ T, (F.lab a).book c.c₀) * Real.exp (c.c₀ * Φ) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  let v : F.ι → ℝ := fun a => (F.lab a).book c.c₀ * Real.exp (c.lam R₀ j * (F.lab a).m)
  have v0 : ∀ a, 0 ≤ v a := fun a => mul_nonneg (book0 (A0 a) _) (Real.exp_pos _).le
  calc _ ≤ ∑ a ∈ T, ∑ z : M.Cell, if z ∈ (F.lab a).S then v a else 0 := Finset.sum_le_sum fun a _ => by
        obtain ⟨z, hz⟩ := (st.lab a).1.conn.1
        refine le_trans ?_ (Finset.single_le_sum (f := fun z => if z ∈ (F.lab a).S then v a else 0) (fun z _ => by dsimp only; split_ifs <;> [exact v0 a; exact le_rfl]) (Finset.mem_univ z))
        dsimp only; rw [if_pos hz]
        exact le_mul_of_one_le_right (book0 (A0 a) _) (Real.one_le_exp (by positivity))
    _ = ∑ z : M.Cell, ∑ a ∈ T, if z ∈ (F.lab a).S then v a else 0 := Finset.sum_comm
    _ ≤ ∑ z : M.Cell, 1 := Finset.sum_le_sum fun z _ => by
        rw [← Finset.sum_filter]; exact st.B z _ fun a ha => (Finset.mem_filter.1 ha).2
    _ = _ := by simp
theorem tsS {α β : Type*} (f : α ⊕ β → ℝ≥0∞) : ∑' x, f x = ∑' a, f (.inl a) + ∑' b, f (.inr b) := ENNReal.summable.tsum_sum ENNReal.summable
theorem fnS {α β : Type*} {f : α ⊕ β → ℝ≥0∞} (h1 : ∑' a, f (.inl a) ≠ ⊤) (h2 : ∑' b, f (.inr b) ≠ ⊤) : ∑' x, f x ≠ ⊤ := by rw [tsS]; exact ENNReal.add_ne_top.2 ⟨h1, h2⟩
include hM hc th st in
/-- sums over the eligible labels -/
theorem sE (C : ℝ) (hC : 0 ≤ C) (p : F.ι → Prop) : ∑' a : {a // p a}, ENNReal.ofReal (C * (F.lab a.1).A) ≠ ⊤ := by
  have : ∀ a : {a // p a}, ENNReal.ofReal (C * (F.lab a.1).A) = ENNReal.ofReal C * ENNReal.ofReal (F.lab a.1).A := fun a => ENNReal.ofReal_mul hC
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (sF hM hc th st) (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _))
include hM hc th st in
theorem dA_le (a : F.ι) : dA RR c.c₀ (F.lab a) ≤ 6 * RR ^ 6 * (F.lab a).A := mul_le_mul_of_nonneg_left (book_le hM hc th st a) (by have := Rj0 hc th.h1 j; positivity)
include hM hc th st in
theorem sP : ∑' p : Particle F (2 ^ j), ENNReal.ofReal (p.asLabel U F RR (2 ^ j) c.c₀).A ≠ ⊤ := by
  have r0 := Rj0 hc th.h1 j
  refine fnS (f := fun p : F.ι ⊕ {a : F.ι // Elig (2 ^ j) (F.lab a)} => ENNReal.ofReal (Particle.asLabel U F RR (2 ^ j) c.c₀ p).A) (sF hM hc th st) ?_
  exact ne_top_of_le_ne_top (sE hM hc th st (6 * RR ^ 6) (by positivity) _) (ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (dA_le hM hc th st a.1))
include hM hc th hk st in
theorem sC : ∑' q : CIx F RR (2 ^ j), ENNReal.ofReal (cluster U F RR (2 ^ j) c.c₀ q).A ≠ ⊤ := by
  have h := ls_fin (sP (U := U) hM hc th st)
  refine ne_top_of_le_ne_top h (le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun q : CIx F RR (2 ^ j) => (q.1 : Ls (Particle F (2 ^ j)))) Subtype.val_injective _))
  refine tsum_congr fun q => ?_
  have A0 : ∀ i, 0 ≤ ((q.1.2 i).asLabel U F RR (2 ^ j) c.c₀).A := fun i => (part_ok hM hc th hk st _).A0
  show ENNReal.ofReal (((q.1.1.factorial : ℝ)⁻¹) * ∏ i, ((q.1.2 i).asLabel U F RR (2 ^ j) c.c₀).A) = _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => A0 i]
  congr 1
  unfold wf
  rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
end fin
/-! ## the two families over the common index set -/
/-- clusters, ineligible labels, eligible labels -/
abbrev B0 (F : Fam M g) (R : ℝ) (W : ℕ) := CIx F R W ⊕ {a : F.ι // ¬ Elig W (F.lab a)} ⊕ {a : F.ι // Elig W (F.lab a)}
def l1 (U : Pot M) (F : Fam M g) (R : ℝ) (W : ℕ) (c₀ : ℝ) : B0 F R W × Fin 3 → Label M g
  | (.inl q, k) => if k = 0 then cluster U F R W c₀ q else zl M g
  | (.inr (.inl a), k) => if k = 0 then F.lab a.1 else zl M g
  | (.inr (.inr a), k) => if k = 0 then F.lab a.1 else if k = 1 then Particle.asLabel U F R W c₀ (.inr a) else zl M g
def l2 (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (c₀ ε : ℝ) : B0 F R W × Fin 3 → Label M g
  | (.inl q, k) => if k = 0 then cluster U F R W c₀ q else zl M g
  | (.inr (.inl a), k) => if k = 0 then F.lab a.1 else zl M g
  | (.inr (.inr a), k) => (newFam U F R W j c₀ ε).lab (.inr (.inr (k, a)))
def sB (U : Pot M) (F : Fam M g) (R : ℝ) (W : ℕ) (c₀ : ℝ) : B0 F R W → Finset M.Cell
  | .inl q => (cluster U F R W c₀ q).S
  | .inr (.inl a) => (F.lab a.1).S
  | .inr (.inr a) => M.B (F.lab a.1).anchor (32 * R)
section lab
include hM hc th hk st hy in
theorem p_lo (p : Particle F (2 ^ j)) : LO mG agree y (p.asLabel U F RR (2 ^ j) c.c₀) := LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (part_ok hM hc th hk st p) hy
include hM hc th hk st h4 hy in
theorem n_lo (a) : LO mG agree y ((newFam U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)).lab a) := LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (new_lab hM hc th hk st h4 a) hy
include hM hc th hk st h4 hy in
theorem l1_lo : ∀ p, LO mG agree y (l1 U F RR (2 ^ j) c.c₀ p) := by
  rintro ⟨q | a | a, k⟩ <;> unfold l1 <;> dsimp only
  · split_ifs; exacts [n_lo hM hc th hk st h4 hy (.inl q), zl_lo]
  · split_ifs; exacts [n_lo hM hc th hk st h4 hy (.inr (.inl a)), zl_lo]
  · split_ifs; exacts [p_lo hM hc th hk st hy (.inl a.1), p_lo hM hc th hk st hy (.inr a), zl_lo]
include hM hc th hk st h4 hy in
theorem l2_lo : ∀ p, LO mG agree y (l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) p) := by
  rintro ⟨q | a | a, k⟩ <;> unfold l2 <;> dsimp only
  · split_ifs; exacts [n_lo hM hc th hk st h4 hy (.inl q), zl_lo]
  · split_ifs; exacts [n_lo hM hc th hk st h4 hy (.inr (.inl a)), zl_lo]
  · exact n_lo hM hc th hk st h4 hy _
include hM hc th hk st h4 in
theorem l1_S : ∀ b k, (l1 U F RR (2 ^ j) c.c₀ (b, k)).S ⊆ sB U F RR (2 ^ j) c.c₀ b := by
  rintro (q | a | a) k <;> unfold l1 sB <;> dsimp only
  · split_ifs; exacts [subset_rfl, Finset.empty_subset _]
  · split_ifs; exacts [subset_rfl, Finset.empty_subset _]
  · split_ifs; exacts [S32 hM hc th hk st a.2, subset_rfl, Finset.empty_subset _]
include hM hc th hk st h4 in
theorem l2_S : ∀ b k, (l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (b, k)).S ⊆ sB U F RR (2 ^ j) c.c₀ b := by
  rintro (q | a | a) k <;> unfold l2 sB <;> dsimp only
  · split_ifs; exacts [subset_rfl, Finset.empty_subset _]
  · split_ifs; exacts [subset_rfl, Finset.empty_subset _]
  · unfold newFam; dsimp only; split_ifs <;> exact subset_rfl
theorem fn3 {B : Type} {f : B × Fin 3 → ℝ≥0∞} (h : ∀ k, ∑' b, f (b, k) ≠ ⊤) : ∑' p, f p ≠ ⊤ := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]; exact ENNReal.sum_ne_top.2 fun k _ => h k
include hM hc th hk st h4 hy in
theorem l1_LS : LS mG agree y (l1 U F RR (2 ^ j) c.c₀) := by
  have r0 := Rj0 hc th.h1 j
  refine ⟨l1_lo hM hc th hk st h4 hy, fn3 fun k => fnS ?_ (fnS ?_ ?_)⟩ <;> unfold l1 <;> dsimp only
  · split_ifs
    · exact sC hM hc th hk st
    · simp [zl]
  · split_ifs
    · simpa using sE hM hc th st 1 zero_le_one fun a => ¬ Elig (2 ^ j) (F.lab a)
    · simp [zl]
  · split_ifs
    · simpa using sE hM hc th st 1 zero_le_one fun a => Elig (2 ^ j) (F.lab a)
    · exact ne_top_of_le_ne_top (sE hM hc th st (6 * RR ^ 6) (by positivity) _) (ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (dA_le hM hc th st a.1))
    · simp [zl]
include hM hc th hk st h4 hy in
theorem l2_LS : LS mG agree y (l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)) := by
  have r0 := Rj0 hc th.h1 j
  have e0 := eps0 hM hc th hk st
  refine ⟨l2_lo hM hc th hk st h4 hy, fn3 fun k => fnS ?_ (fnS ?_ ?_)⟩ <;> unfold l2 <;> dsimp only
  · split_ifs
    · exact sC hM hc th hk st
    · simp [zl]
  · split_ifs
    · simpa using sE hM hc th st 1 zero_le_one fun a => ¬ Elig (2 ^ j) (F.lab a)
    · simp [zl]
  · unfold newFam; dsimp only; split_ifs
    · simpa [failed] using sE hM hc th st 1 zero_le_one fun a => Elig (2 ^ j) (F.lab a)
    · refine ne_top_of_le_ne_top (sE hM hc th st (c.eps R₀ j) e0 _) (ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (le_of_eq (mul_comm _ _)))
    · refine ne_top_of_le_ne_top (sE hM hc th st (c.eps R₀ j * (6 * RR ^ 6)) (by positivity) _) (ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal ?_)
      have := mul_le_mul_of_nonneg_right (dA_le hM hc th st a.1) e0
      exact this.trans (le_of_eq (by ring))
end lab
/-! ## Step 3 -/
theorem t1_zl {E : M.Hist → ML M → ℂ} {Go : ML M} : t1 E Go (zl M g) y = 0 := by
  unfold t1; simp [zl]
variable {K : ℝ≥0} (hE : EO mG g (dn U (Vpot U F (c.Rj R₀ j) (2 ^ j) j) y) K)
include hM hc th hk st h4 hN cut off ev hy hE in
/-- one coordinate -/
theorem step3a {n : ℕ} (x : Fin n → B0 F RR (2 ^ j)) (hx : Pairwise fun i l => Disjoint (sB U F RR (2 ^ j) c.c₀ (x i)) (sB U F RR (2 ^ j) c.c₀ (x l))) (i : Fin n) (o : Fin n → Label M g)
    (ho : ∀ l, ∃ k, o l = l1 U F RR (2 ^ j) c.c₀ (x l, k) ∨ o l = l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (x l, k)) :
    ∑ k : Fin 3, Te (Function.update o i (l1 U F RR (2 ^ j) c.c₀ (x i, k))) (dn U VV y) y = ∑ k : Fin 3, Te (Function.update o i (l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (x i, k))) (dn U VV y) y := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  rcases hb : x i with q | a | a
  · rfl
  · rfl
  · have lo : ∀ l, LO mG agree y (o l) := fun l => by
      obtain ⟨k, h | h⟩ := ho l <;> rw [h]
      exacts [l1_lo hM hc th hk st h4 hy _, l2_lo hM hc th hk st h4 hy _]
    have Sl : ∀ l, (o l).S ⊆ sB U F RR (2 ^ j) c.c₀ (x l) := fun l => by
      obtain ⟨k, h | h⟩ := ho l <;> rw [h]
      exacts [l1_S hM hc th hk st h4 _ _, l2_S hM hc th hk st h4 _ _]
    refine rep1 ev hE o lo i (fun k => l1 U F RR (2 ^ j) c.c₀ (.inr (.inr a), k)) (fun k => l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (.inr (.inr a), k)) (fun k => l1_lo hM hc th hk st h4 hy _) (fun k => l2_lo hM hc th hk st h4 hy _) ?_
    have dj : ∀ l, Disjoint (o (i.succAbove l)).S (M.B (F.lab a.1).anchor (32 * c.Rj R₀ j)) := fun l => by
      have h := hx (Fin.succAbove_ne i l)
      dsimp only at h
      rw [hb] at h
      exact h.mono_left (Sl _)
    filter_upwards [Ho_ae ev hE (fun l => o (i.succAbove l)) (fun l => lo _) hM.lx.amono _ dj] with θ ⟨⟨K', h1⟩, h2, h3⟩
    have s := single hM hc th hk st h4 hN cut off ev hy a.2 h2 h1 h3
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have z := t1_zl (M := M) (g := g) (y := y) (E := fun ω G => dn U VV y ω G * Ho (fun l => o (i.succAbove l)) y θ ω G) (Go := unM (fun l => o (i.succAbove l)) θ)
    show t1 _ _ (F.lab a.1) y + t1 _ _ (Particle.asLabel U F RR (2 ^ j) c.c₀ (.inr a)) y + t1 _ _ (zl M g) y = t1 _ _ (failed RR (2 ^ j) (F.lab a.1)) y + t1 _ _ (trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a.1)) y + t1 _ _ (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a.1)) y
    rw [z, add_zero]; exact s
include hM hc th hk st h4 hN cut off ev hy hE in
/-- **Step 3 of Theorem C.5** -/
theorem step3 : Zs (l1 U F RR (2 ^ j) c.c₀) (fun p => sB U F RR (2 ^ j) c.c₀ p.1) (dn U VV y) y = Zs (l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)) (fun p => sB U F RR (2 ^ j) c.c₀ p.1) (dn U VV y) y := by
  rw [fib3 ev hE (l1_LS hM hc th hk st h4 hy), fib3 ev hE (l2_LS hM hc th hk st h4 hy)]
  refine tsum_congr fun x => ?_
  congr 1
  by_cases h : Pairwise fun i l => Disjoint (sB U F RR (2 ^ j) c.c₀ (x.2 i)) (sB U F RR (2 ^ j) c.c₀ (x.2 l))
  · rw [if_pos h, if_pos h]
    exact hyb (fun o => Te o (dn U VV y) y) (fun i k => l1 U F RR (2 ^ j) c.c₀ (x.2 i, k)) (fun i k => l2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (x.2 i, k)) fun i o ho => step3a hM hc th hk st h4 hN cut off ev hy hE x.2 h i o ho
  · rw [if_neg h, if_neg h]
end FH.PF
#print axioms FH.PF.step3
