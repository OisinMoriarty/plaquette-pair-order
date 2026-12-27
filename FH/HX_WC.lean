/-
FH.HX_WC: **Lemma E.12** (`FHE.E_12`) proved outright. The layer fields are those of `HX_WB` (piecewise affine normal components; other fields than in the text).
No axioms, no `sorry`.
-/
import FH.HX_WB
import FH.ER_Tile
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-! ## norm lemmas -/
lemma en_er {U : Set V} {J : V → V} (h : L2v U J) : ∫⁻ x in U, er (sq (J x)) = er (en U J) := by
  unfold en er; exact (ofReal_integral_eq_lintegral_ofReal h.isq (Eventually.of_forall fun _ => sq_nn _)).symm
lemma en_tri {U : Set V} {J p : V → V} (h : L2v U J) (h' : L2v U p) : Real.sqrt (en U fun x => J x + p x) ≤ Real.sqrt (en U J) + Real.sqrt (en U p) := by
  have e : en U (fun x => J x + p x) = en U J + 2 * ip U J p + en U p := by
    have i1 : IntegrableOn (fun x => sq (J x) + 2 * dot (J x) (p x)) U := h.isq.add ((h.dot h').const_mul 2)
    unfold en ip; rw [← integral_const_mul, ← integral_add h.isq ((h.dot h').const_mul 2)]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (integral_add i1 h'.isq)
    simp only [sq_add]
  have c := (abs_le.1 (cs h h')).2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [e]; nlinarith [Real.sq_sqrt (en_nn U J), Real.sq_sqrt (en_nn U p)]
lemma en_lim {U : Set V} {F : ℕ → V → V} {G : V → V} {B : ℝ} (hB : 0 ≤ B) (hF : ∀ n, L2v U (F n)) (hG : Measurable G) (hl : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hb : ∀ᶠ n in atTop, Real.sqrt (en U (F n)) ≤ B) : L2v U G ∧ Real.sqrt (en U G) ≤ B := by
  have h1 : ∫⁻ x in U, er (sq (G x)) ≤ er (B ^ 2) := by
    calc _ = ∫⁻ x in U, liminf (fun n => er (sq (F n x))) atTop := by
          refine lintegral_congr_ae (hl.mono fun x hx => ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp ((sq_cont.tendsto _).comp hx)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x in U, er (sq (F n x))) atTop := lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp (msq (hF n).1)
      _ ≤ _ := by
          refine liminf_le_of_frequently_le' (hb.mono fun n hn => ?_).frequently
          rw [en_er (hF n)]; refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.sq_sqrt (en_nn U (F n))]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  have h2 : L2v U G := ⟨hG, h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h2, Real.sqrt_le_iff.2 ⟨hB, ?_⟩⟩
  rw [en_er h2] at h1; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-! ## the data -/
/-- `ℓ` on the square `(a,b)` of the face `F`, zero outside -/
def lx (l : Flux) (j : ℕ) (F : Face) (a b : ℕ) : ℝ := if h : a < 2 ^ j ∧ b < 2 ^ j then l j (F, ![⟨a, h.1⟩, ⟨b, h.2⟩]) else 0
lemma lx_eq (l : Flux) {j : ℕ} (P : Dy j) : lx l j P.1 (P.2 0) (P.2 1) = l j P := by
  unfold lx; rw [dif_pos ⟨(P.2 0).2, (P.2 1).2⟩]; congr 1
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> rfl
lemma lx_lin (l l' : Flux) (c : ℝ) (j F a b) : lx (fun j P => c * l j P + l' j P) j F a b = c * lx l j F a b + lx l' j F a b := by unfold lx; split_ifs <;> ring
/-- the density of layer `i`: `g_{i+1} - g_i` -/
def Rl (l : Flux) (i : ℕ) (F : Face) (a b : ℕ) : ℝ := 4 ^ (i + 1) * lx l (i + 1) F a b - 4 ^ i * lx l i F (a / 2) (b / 2)
lemma sum_Dy {j : ℕ} (g : Face → ℕ → ℕ → ℝ) : ∑ P : Dy j, g P.1 (P.2 0) (P.2 1) = ∑ F, ∑ a ∈ Finset.range (2 ^ j), ∑ b ∈ Finset.range (2 ^ j), g F a b := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun F _ => dsum _ (g F)
lemma lx_add {l : Flux} (hl : Additive l) (i : ℕ) (F : Face) {m p : ℕ} (hm : m < 2 ^ i) (hp : p < 2 ^ i) :
    lx l i F m p = lx l (i + 1) F (2 * m) (2 * p) + lx l (i + 1) F (2 * m + 1) (2 * p) + lx l (i + 1) F (2 * m) (2 * p + 1) + lx l (i + 1) F (2 * m + 1) (2 * p + 1) := by
  have h := hl i (F, ![⟨m, hm⟩, ⟨p, hp⟩])
  have e0 : lx l i F m p = l i (F, ![⟨m, hm⟩, ⟨p, hp⟩]) := by unfold lx; rw [dif_pos ⟨hm, hp⟩]
  have e1 : ∀ P' : Dy (i + 1), (if par P' = (F, ![⟨m, hm⟩, ⟨p, hp⟩]) then l (i + 1) P' else 0) = (fun (G : Face) (a b : ℕ) => if G = F ∧ a / 2 = m ∧ b / 2 = p then lx l (i + 1) G a b else 0) P'.1 (P'.2 0) (P'.2 1) := fun P' => by
    simp only [lx_eq]
    refine if_congr ?_ rfl rfl
    unfold par; rw [Prod.ext_iff, funext_iff, Fin.forall_fin_two]; simp [Fin.ext_iff]
  rw [e0, h, Finset.sum_congr rfl fun P' _ => e1 P', sum_Dy (fun (G : Face) (a b : ℕ) => if G = F ∧ a / 2 = m ∧ b / 2 = p then lx l (i + 1) G a b else 0), Finset.sum_eq_single F (fun G _ hG => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => hG h.1) (fun h => absurd (Finset.mem_univ _) h)]
  rw [show 2 ^ (i + 1) = 2 * 2 ^ i from pow_succ' 2 i, sum_two, Finset.sum_eq_single m, sum_two, sum_two, Finset.sum_eq_single p, Finset.sum_eq_single p]
  · have a1 : 2 * m / 2 = m := by omega
    have a2 : (2 * m + 1) / 2 = m := by omega
    have a3 : 2 * p / 2 = p := by omega
    have a4 : (2 * p + 1) / 2 = p := by omega
    simp only [a1, a2, a3, a4, and_self, if_true]; ring
  · intro q _ hq; rw [if_neg fun h => hq (by have := h.2.2; omega), if_neg fun h => hq (by have := h.2.2; omega), add_zero]
  · intro h; exact absurd (Finset.mem_range.2 hp) h
  · intro q _ hq; rw [if_neg fun h => hq (by have := h.2.2; omega), if_neg fun h => hq (by have := h.2.2; omega), add_zero]
  · intro h; exact absurd (Finset.mem_range.2 hp) h
  · intro q _ hq
    rw [Finset.sum_eq_zero fun b _ => if_neg fun h => hq (by have := h.2.1; omega), Finset.sum_eq_zero fun b _ => if_neg fun h => hq (by have := h.2.1; omega), add_zero]
  · intro h; exact absurd (Finset.mem_range.2 hm) h
lemma Rl_block {l : Flux} (hl : Additive l) (i : ℕ) (F : Face) : ∀ m < 2 ^ i, ∀ p < 2 ^ i, Rl l i F (2 * m) (2 * p) + Rl l i F (2 * m + 1) (2 * p) + Rl l i F (2 * m) (2 * p + 1) + Rl l i F (2 * m + 1) (2 * p + 1) = 0 := by
  intro m hm p hp
  unfold Rl
  rw [show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega, lx_add hl i F hm hp, pow_succ]; ring
lemma Rl_sq {l : Flux} (hl : Additive l) (i : ℕ) : ∑ F, ∑ a ∈ Finset.range (2 * 2 ^ i), ∑ b ∈ Finset.range (2 * 2 ^ i), Rl l i F a b ^ 2 ≤ 16 ^ (i + 1) * ∑ P : Dy (i + 1), l (i + 1) P ^ 2 := by
  have e : ∑ P : Dy (i + 1), l (i + 1) P ^ 2 = ∑ F, ∑ a ∈ Finset.range (2 * 2 ^ i), ∑ b ∈ Finset.range (2 * 2 ^ i), lx l (i + 1) F a b ^ 2 := by
    rw [← show 2 ^ (i + 1) = 2 * 2 ^ i from pow_succ' 2 i, ← sum_Dy fun F a b => lx l (i + 1) F a b ^ 2]
    exact Finset.sum_congr rfl fun P _ => by simp only [lx_eq]
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun F _ => ?_
  rw [sum_two, sum_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [sum_two, sum_two, sum_two, sum_two, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  unfold Rl
  rw [show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega, lx_add hl i F (Finset.mem_range.1 hm) (Finset.mem_range.1 hp)]
  rw [show (16:ℝ) ^ (i + 1) = (4 * 4 ^ i) * (4 * 4 ^ i) by rw [show (16:ℝ) = 4 * 4 by norm_num, mul_pow, pow_succ]; ring, show (4:ℝ) ^ (i + 1) = 4 * 4 ^ i from pow_succ' 4 i]
  generalize lx l (i + 1) F (2 * m) (2 * p) = x1; generalize lx l (i + 1) F (2 * m + 1) (2 * p) = x2; generalize lx l (i + 1) F (2 * m) (2 * p + 1) = x3; generalize lx l (i + 1) F (2 * m + 1) (2 * p + 1) = x4
  generalize (4:ℝ) ^ i = c
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (x1 + x2 + x3 + x4))]

/-! ## the fields -/
def W0 (l : Flux) : V → V := RT 0 fun i k => if k i = 0 then -lx l 0 (i, false) 0 0 else lx l 0 (i, true) 0 0
def Wi (i : ℕ) (l : Flux) : V → V := RT (i + 1) (pW (2 ^ (i + 1)) (Rl l i))
def Uinf (l : Flux) : V → V := fun x => W0 l x + ∑' i, Wi i l x
lemma W0_lin (l l' : Flux) (c : ℝ) (x : V) : W0 (fun j P => c * l j P + l' j P) x = c • W0 l x + W0 l' x := by
  unfold W0; rw [← RT_lin]; congr 1; funext i k; simp only [lx_lin]; split_ifs <;> ring
lemma Wi_lin (i : ℕ) (l l' : Flux) (c : ℝ) (x : V) : Wi i (fun j P => c * l j P + l' j P) x = c • Wi i l x + Wi i l' x := by
  unfold Wi; rw [← RT_lin, ← pW_lin]; congr 2; funext F a b; unfold Rl; simp only [lx_lin]; ring
lemma tint_child {f : V → ℝ} (hf : Continuous f) {j : ℕ} (P : Dy j) : tint f P = ∑ P' : Dy (j + 1), if par P' = P then tint f P' else 0 := by
  classical
  have h1 : IntegrableOn (fun p => f (fpt P.1 p)) (⋃ P' : {P' : Dy (j + 1) // par P' = P}, tile P'.1) := by rw [← tile_children P]; exact face_int' hf _ (tile_sub P)
  unfold tint
  rw [tile_children P, integral_iUnion (fun P' => meas_tile _) (children_disj P) h1, tsum_fintype, ← Finset.sum_filter]
  have key := (Finset.sum_subtype (F := inferInstance) (p := fun P' : Dy (j + 1) => par P' = P) (Finset.univ.filter fun P' : Dy (j + 1) => par P' = P) (fun x => by simp) fun P' => ∫ p in tile P', f (fpt P'.1 p))
  rw [key]
  refine Finset.sum_congr (by ext; simp) fun P' _ => ?_
  have : P'.1.1 = P.1 := congrArg Prod.fst P'.2
  rw [this]
lemma W0_ip {l : Flux} (ht : tot l = 0) {f : V → ℝ} (hf : Smooth f) : ip Q (W0 l) (grad f) = pairJ l 0 f := by
  have e : pairJ l 0 f = tcInt (fun P : Dy 0 => l 0 P) f := by unfold pairJ tcInt; simp
  have z : ∀ x : Fin (2 ^ 0), (x : ℕ) = 0 := fun x => by have := x.2; simp only [pow_zero] at this; omega
  rw [e]
  refine RT_tc hf (fun k => ?_) fun P => ?_
  · have : tot l = ∑ i : Fin 3, (lx l 0 (i, true) 0 0 + lx l 0 (i, false) 0 0) := by
      unfold tot; rw [Finset.sum_congr rfl fun P _ => (lx_eq l P).symm, sum_Dy fun F a b => lx l 0 F a b, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]; simp
    rw [← ht, this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [up_self, z, if_neg (show ¬(0 + 1 = 0) by omega), if_pos (z _)]; ring
  · obtain ⟨⟨i, b⟩, q⟩ := P
    rw [← lx_eq l ((i, b), q)]
    simp only [Fin.insertNth_apply_same, z]
    cases b <;> simp [sg]
lemma W0_en {A α : ℝ} {l : Flux} (h : E14 α A l) : en Q (W0 l) ≤ A := by
  have z : ∀ x : Fin (2 ^ 0), (x : ℕ) = 0 := fun x => by have := x.2; simp only [pow_zero] at this; omega
  refine (RT_en 0 _).trans ?_
  have h1 : ∑ P : Dy 0, l 0 P ^ 2 ≤ A := by simpa using h 1
  refine le_trans (le_of_eq ?_) h1
  have : ∑ P : Dy 0, l 0 P ^ 2 = ∑ i : Fin 3, (lx l 0 (i, true) 0 0 ^ 2 + lx l 0 (i, false) 0 0 ^ 2) := by
    rw [Finset.sum_congr rfl fun P _ => congrArg (· ^ 2) (lx_eq l P).symm, sum_Dy fun F a b => lx l 0 F a b ^ 2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]; simp
  rw [this]
  haveI : Unique (Cx 0) := ⟨⟨fun _ => ⟨0, by norm_num⟩⟩, fun k => funext fun i => Fin.ext (z _)⟩
  rw [Fintype.sum_unique, pow_zero, inv_one, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [up_self, z, if_neg (show ¬(0 + 1 = 0) by omega), if_pos (z _)]; ring
lemma Wi_ip {l : Flux} (hl : Additive l) (i : ℕ) {f : V → ℝ} (hf : Smooth f) : ip Q (Wi i l) (grad f) = pairJ l (i + 1) f - pairJ l i f := by
  have hM : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
  have g1 : ∀ {M : ℕ}, M = 2 * 2 ^ i → ∀ k : Fin 3 → ℕ, (∀ j, k j < M) → ∑ j, (pW M (Rl l i) j (up k j) - pW M (Rl l i) j k) = 0 := fun h k hk => by subst h; exact pW_div (Rl_block hl i) hk
  have g2 : ∀ {M : ℕ}, M = 2 * 2 ^ i → ∀ (F : Face) (q : Fin 2 → ℕ), sg F.2 * pW M (Rl l i) F.1 (Fin.insertNth (α := fun _ => ℕ) F.1 (if F.2 then M else 0) q) = Rl l i F (q 0) (q 1) :=
    fun h F q => by subst h; exact pW_bd Nat.one_le_two_pow F q
  have := RT_tc (n := i + 1) (φ := pW (2 ^ (i + 1)) (Rl l i)) (r := fun P => Rl l i P.1 (P.2 0) (P.2 1)) hf (fun k => g1 hM _ fun j => (k j).2) fun P => g2 hM P.1 fun j => P.2 j
  unfold Wi; rw [this]
  have hp : ∀ P' : Dy (i + 1), Rl l i P'.1 (P'.2 0) (P'.2 1) = 4 ^ (i + 1) * l (i + 1) P' - 4 ^ i * l i (par P') := fun P' => by
    have e : lx l i P'.1 ((P'.2 0 : ℕ) / 2) ((P'.2 1 : ℕ) / 2) = l i (par P') := lx_eq l (par P')
    unfold Rl; rw [lx_eq, e]
  have h1 : pairJ l i f = ∑ P' : Dy (i + 1), 4 ^ i * l i (par P') * tint f P' := by
    classical
    unfold pairJ
    calc _ = ∑ P : Dy i, ∑ P' : Dy (i + 1), if par P' = P then 4 ^ i * l i (par P') * tint f P' else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [tint_child hf.continuous P, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P' _ => ?_
          by_cases h : par P' = P
          · rw [if_pos h, if_pos h, h]; ring
          · rw [if_neg h, if_neg h, mul_zero]
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P' _ => ?_
          rw [Finset.sum_ite_eq]; simp
  rw [h1]; unfold pairJ tcInt
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun P' _ => by show Rl l i P'.1 (P'.2 0) (P'.2 1) * _ = _; rw [hp]; ring
lemma Wi_en {α A : ℝ} {l : Flux} (hl : Additive l) (h : E14 α A l) (hα : 0 < α) (i : ℕ) : Real.sqrt (en Q (Wi i l)) ≤ 4 * Real.sqrt A * 2 ^ (-(α * i / 2)) := by
  have hA := E14_nn h
  have hM : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
  have g : ∀ {M : ℕ}, M = 2 * 2 ^ i → ∑ k : Fin 3 → Fin M, ∑ j, (pW M (Rl l i) j (fun t => k t) ^ 2 + pW M (Rl l i) j (up (fun t => k t) j) ^ 2) ≤ 15 * (16 ^ (i + 1) * ∑ P : Dy (i + 1), l (i + 1) P ^ 2) := fun h => by
    subst h; exact (pW_en Nat.one_le_two_pow (Rl_block hl i)).trans (by gcongr; exact Rl_sq hl i)
  have e14 : (2:ℝ) ^ (α * (i + 1 : ℕ)) * (2 ^ (i + 1) * ∑ P : Dy (i + 1), l (i + 1) P ^ 2) ≤ A := by
    refine le_trans ?_ (h (i + 2))
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f := fun j : ℕ => (2:ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * l j P ^ 2) (fun j _ => by positivity) (Finset.mem_range.2 (by omega))
  have h1 : 2 ^ (i + 1) * ∑ P : Dy (i + 1), l (i + 1) P ^ 2 ≤ A * 2 ^ (-(α * i)) := by
    have p1 : (0:ℝ) < 2 ^ (α * (i + 1 : ℕ)) := by positivity
    have e : (2:ℝ) ^ (-(α * i)) * 2 ^ (α * (i + 1 : ℕ)) = 2 ^ α := by rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have e1 : (1:ℝ) ≤ 2 ^ α := Real.one_le_rpow one_le_two hα.le
    rw [← mul_le_mul_iff_left₀ p1]
    calc _ ≤ A := by rw [mul_comm]; exact e14
      _ ≤ A * 2 ^ α := le_mul_of_one_le_right hA e1
      _ = _ := by rw [mul_assoc, e]
  have h2 : en Q (Wi i l) ≤ 16 * A * 2 ^ (-(α * i)) := by
    refine (RT_en (i + 1) _).trans ?_
    calc _ ≤ ((8:ℝ) ^ (i + 1))⁻¹ * (15 * (16 ^ (i + 1) * ∑ P : Dy (i + 1), l (i + 1) P ^ 2)) := by gcongr; exact g hM
      _ = 15 * (2 ^ (i + 1) * ∑ P : Dy (i + 1), l (i + 1) P ^ 2) := by
          rw [show (16:ℝ) ^ (i + 1) = 8 ^ (i + 1) * 2 ^ (i + 1) by rw [← mul_pow]; norm_num]; field_simp
      _ ≤ 15 * (A * 2 ^ (-(α * i))) := by gcongr
      _ ≤ _ := by have : 0 ≤ A * (2:ℝ) ^ (-(α * i)) := by positivity
                  nlinarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans (le_of_eq ?_)⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, ← Real.rpow_natCast (2 ^ (-(α * i / 2))) 2, ← Real.rpow_mul two_pos.le]
  norm_num
lemma Wi_supp (i : ℕ) (l : Flux) {x : V} (hx : x ∈ Q) (hs : x ∉ strip (2 ^ (-(i : ℝ)))) : Wi i l x = 0 := by
  by_cases h : ∃ k : Cx (i + 1), x ∈ cell (i + 1) k
  · obtain ⟨k, hk⟩ := h
    have hr : (2:ℝ) ^ (-(i : ℝ)) = 2 / 2 ^ (i + 1) := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_succ]; field_simp
    have hd : ∀ j, 2 ≤ (k j : ℕ) ∧ (k j : ℕ) + 3 ≤ 2 ^ (i + 1) := fun j => by
      have h1 : ¬(x j < 2 ^ (-(i : ℝ)) ∨ 1 - 2 ^ (-(i : ℝ)) < x j) := fun h => hs ⟨hx, j, h⟩
      push_neg at h1; rw [hr] at h1
      obtain ⟨a, b⟩ := hk j
      have p : (0:ℝ) < 2 ^ (i + 1) := by positivity
      have c1 := h1.1.trans_lt b
      have c2 := a.trans_le h1.2
      rw [div_lt_div_iff_of_pos_right p] at c1
      rw [one_sub_div p.ne', div_lt_div_iff_of_pos_right p] at c2
      have c1' : 2 < (k j : ℕ) + 1 := by exact_mod_cast c1
      have c2' : (k j : ℕ) + 2 < 2 ^ (i + 1) := by have : ((k j : ℕ) : ℝ) + 2 < 2 ^ (i + 1) := by linarith
                                                   exact_mod_cast this
      omega
    funext j
    obtain ⟨t, _, _, e⟩ := RT_in (φ := pW (2 ^ (i + 1)) (Rl l i)) hk j
    obtain ⟨z1, z2⟩ := pW_deep (R := Rl l i) (k := fun j => k j) hd j
    unfold Wi; rw [e, z1, z2]; simp
  · push_neg at h; unfold Wi RT; exact PW_out h
lemma Wi_out (i : ℕ) (l : Flux) {x : V} (hx : x ∉ Q) : Wi i l x = 0 := by unfold Wi RT; exact PW_out fun k h => hx (cell_Q _ k h)
/-- at every point the sum is finite -/
lemma Uinf_ev (l : Flux) (x : V) : ∃ J, ∀ j ≥ J, Uinf l x = Uj W0 Wi l j x := by
  have key : ∃ J, ∀ i ≥ J, Wi i l x = 0 := by
    by_cases hx : x ∈ Q
    · obtain ⟨d, hd, hd2⟩ : ∃ d > 0, ∀ i, d ≤ x i ∧ d ≤ 1 - x i := by
        refine ⟨Finset.univ.inf' Finset.univ_nonempty fun i => min (x i) (1 - x i), ?_, fun i => ?_⟩
        · rw [gt_iff_lt, Finset.lt_inf'_iff]; exact fun i _ => lt_min (hx i).1 (by linarith [(hx i).2])
        · have := Finset.inf'_le (fun i => min (x i) (1 - x i)) (Finset.mem_univ i)
          exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/2:ℝ) < 1)
      refine ⟨J, fun i hi => Wi_supp i l hx ?_⟩
      have : (2:ℝ) ^ (-(i : ℝ)) ≤ d := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow]
        have : (2⁻¹:ℝ) ^ i ≤ 2⁻¹ ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
        norm_num at hJ this ⊢; linarith
      rintro ⟨_, j, h | h⟩
      · linarith [(hd2 j).1]
      · linarith [(hd2 j).2]
    · exact ⟨0, fun i _ => Wi_out i l hx⟩
  obtain ⟨J, hJ⟩ := key
  refine ⟨J, fun j hj => ?_⟩
  unfold Uinf Uj; congr 1
  exact tsum_eq_sum fun i hi => hJ i (hj.trans (by simpa using hi))
lemma Uj_succ (l : Flux) (j : ℕ) : Uj W0 Wi l (j + 1) = fun x => Uj W0 Wi l j x + Wi j l x := by funext x; unfold Uj; rw [Finset.sum_range_succ, add_assoc]
lemma Uj_L2 (l : Flux) (j : ℕ) : L2v Q (Uj W0 Wi l j) := by
  induction j with
  | zero => have : Uj W0 Wi l 0 = W0 l := by funext x; simp [Uj]
            rw [this]; exact (RT_bdd _ _).L2
  | succ j ih => rw [Uj_succ]; exact ih.add (RT_bdd _ _).L2
/-- **Lemma E.12** -/
theorem E_12_proof : E_12 := by
  refine ⟨W0, Wi, Uinf, W0_lin, Wi_lin, fun α hα hα1 => ?_⟩
  set g : ℝ := 2 ^ (-(α / 2)) with hg
  have g0 : 0 < g := by positivity
  have g1 : g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have gp : ∀ i : ℕ, (2:ℝ) ^ (-(α * i / 2)) = g ^ i := fun i => by rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have g1' : 0 < 1 - g := by linarith
  refine ⟨5 / (1 - g), by positivity, fun A l hl h ht => ?_⟩
  have hA := E14_nn h
  have wL : ∀ i, L2v Q (Wi i l) := fun i => (RT_bdd _ _).L2
  have ipj : ∀ j f, Smooth f → ip Q (Uj W0 Wi l j) (grad f) = pairJ l j f := fun j f hf => by
    induction j with
    | zero => have : Uj W0 Wi l 0 = W0 l := by funext x; simp [Uj]
              rw [this]; exact W0_ip ht hf
    | succ j ih =>
      rw [Uj_succ, ip_comm, ip_add (L2v_cont (grad_cont' hf)) (Uj_L2 l j) (wL j), ip_comm, ih, ip_comm, Wi_ip hl j hf]; ring
  have wen : ∀ i, Real.sqrt (en Q (Wi i l)) ≤ 4 * Real.sqrt A * g ^ i := fun i => by rw [← gp]; exact Wi_en hl h hα i
  -- differences of partial sums
  have dif : ∀ j m, Real.sqrt (en Q fun x => Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) ≤ 4 * Real.sqrt A * g ^ j * ((1 - g ^ m) / (1 - g)) := fun j m => by
    induction m with
    | zero => simp [en, sq]
    | succ m ih =>
      have e : (fun x => Uj W0 Wi l (j + (m + 1)) x - Uj W0 Wi l j x) = fun x => (Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) + Wi (j + m) l x := by
        funext x; rw [← add_assoc, Uj_succ]; funext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [e]
      refine (en_tri ((Uj_L2 l _).sub (Uj_L2 l _)) (wL _)).trans ((add_le_add ih (wen _)).trans (le_of_eq ?_))
      rw [pow_add, pow_succ]; field_simp; ring
  have dif' : ∀ j m, Real.sqrt (en Q fun x => Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) ≤ 4 * Real.sqrt A * g ^ j / (1 - g) := fun j m => (dif j m).trans (by
    rw [← mul_div_assoc]; have hc : 0 ≤ 4 * Real.sqrt A * g ^ j := by positivity
    have hc' : 1 - g ^ m ≤ 1 := by linarith [pow_pos g0 m]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc hc') g1'.le)
  have lim : ∀ x, Tendsto (fun j => Uj W0 Wi l j x) atTop (𝓝 (Uinf l x)) := fun x => by
    obtain ⟨J, hJ⟩ := Uinf_ev l x
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨J, hJ⟩)
  have Um : Measurable (Uinf l) := measurable_of_tendsto_metrizable (fun j => (Uj_L2 l j).1) (tendsto_pi_nhds.2 lim)
  have cl : ∀ j, L2v Q (fun x => Uinf l x - Uj W0 Wi l j x) ∧ Real.sqrt (en Q fun x => Uinf l x - Uj W0 Wi l j x) ≤ 4 * Real.sqrt A * g ^ j / (1 - g) := fun j =>
    en_lim (F := fun m x => Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) (by positivity) (fun m => (Uj_L2 l _).sub (Uj_L2 l _)) (Um.sub (Uj_L2 l j).1)
      (Eventually.of_forall fun x => (((lim x).comp (tendsto_add_atTop_nat j)).congr fun m => by simp [add_comm]).sub_const _) (Eventually.of_forall fun m => dif' j m)
  have hU0 : Uj W0 Wi l 0 = W0 l := by funext x; simp [Uj]
  have UL : L2v Q (Uinf l) := by have := (cl 0).1.add (Uj_L2 l 0); simpa using this
  have UN : Real.sqrt (en Q (Uinf l)) ≤ 5 / (1 - g) * Real.sqrt A := by
    have e : Uinf l = fun x => (Uinf l x - Uj W0 Wi l 0 x) + Uj W0 Wi l 0 x := by funext x; simp
    rw [e]
    refine (en_tri (cl 0).1 (Uj_L2 l 0)).trans ?_
    have a := (cl 0).2
    have b : Real.sqrt (en Q (Uj W0 Wi l 0)) ≤ Real.sqrt A := by rw [hU0]; exact Real.sqrt_le_sqrt (W0_en h)
    have c : Real.sqrt A ≤ Real.sqrt A / (1 - g) := by rw [le_div_iff₀ g1']; nlinarith [Real.sqrt_nonneg A]
    rw [pow_zero, mul_one] at a
    calc _ ≤ 4 * Real.sqrt A / (1 - g) + Real.sqrt A / (1 - g) := add_le_add a (b.trans c)
      _ = _ := by ring
  have pl : ∀ j, PL j (Uj W0 Wi l j) := fun j => by
    induction j with
    | zero => rw [hU0]; exact ⟨_, fun _ _ _ => rfl⟩
    | succ j ih => rw [Uj_succ]; exact ih.succ.add ⟨_, fun _ _ _ => rfl⟩
  refine ⟨⟨RT_bdd _ _, fun i => RT_bdd _ _⟩, fun j => ⟨fun η hη => ?_, ipj j⟩, fun i x hx hs => Wi_supp i l hx hs, W0_en h, fun i => Wi_en hl h hα i, UL, fun j => ?_, UN, fun j n hn => ((pl j).mono hn).item4⟩
  · rw [ipj j η hη.1]
    refine Finset.sum_eq_zero fun P _ => ?_
    have : tint η P = 0 := by
      unfold tint
      refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := hη.2.2 h P.1.1
      simp only [fpt, Fin.insertNth_apply_same, lev] at this
      split_ifs at this <;> linarith [this.1, this.2]
    rw [this, mul_zero]
  · refine (cl j).2.trans ?_
    rw [gp]
    calc _ = 4 / (1 - g) * Real.sqrt A * g ^ j := by ring
      _ ≤ _ := by gcongr; norm_num
end FHE
#print axioms FHE.E_12_proof
