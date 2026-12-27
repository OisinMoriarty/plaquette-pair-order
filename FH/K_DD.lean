/-
FH.K_DD: the induction over the laminates of Lemma D.15: a constant vector that is a convex combination of at most `m + 1` target vectors, on a dyadic cube off the boundary. The levels are fixed before the vectors.
No axioms, no `sorry`.
-/
import FH.K_DC
import Mathlib.Topology.Order.IntermediateValue
open MeasureTheory Filter Topology
noncomputable section
namespace FH.K
open FH

def Cm (W : Set V3_D) : ℕ → Set V3_D
  | 0 => W
  | m + 1 => {v | ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ w ∈ W, ∃ w' ∈ Cm W m, v = l • w + (1 - l) • w'}
theorem Cm_bd {W : Set V3_D} {M : ℝ} (h : ∀ w ∈ W, ∀ i, |w i| ≤ M) : ∀ m, ∀ w ∈ Cm W m, ∀ i, |w i| ≤ M
  | 0 => h
  | m + 1 => by
    rintro v ⟨l, h0, h1, w, hw, w', hw', rfl⟩ i
    have a := h w hw i; have b := Cm_bd h m w' hw' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - l)]
    nlinarith

theorem dy_conn (p : Cu) : IsPreconnected (dyCube p) := by
  unfold dyCube; exact isPreconnected_univ_pi fun i => isPreconnected_Ico
/-- off the stripe planes the slope of the sawtooth is constant on a connected set -/
theorem good_sigma {S : Set V3_D} (hS : IsPreconnected S) {s : V3_D → ℝ} (hs : Continuous s) {l : ℝ} (h1 : ∀ x ∈ S, ∀ n : ℤ, s x ≠ n) (h2 : ∀ x ∈ S, ∀ n : ℤ, s x ≠ n + l) :
    (∀ x ∈ S, HasDerivAt (saw l) (1 - l) (s x)) ∨ ∀ x ∈ S, HasDerivAt (saw l) (-l) (s x) := by
  have f0 : ∀ x ∈ S, Int.fract (s x) ≠ 0 := fun x hx h => h1 x hx ⌊s x⌋ (by linarith [Int.self_sub_floor (s x)])
  have fl : ∀ x ∈ S, Int.fract (s x) ≠ l := fun x hx h => h2 x hx ⌊s x⌋ (by linarith [Int.self_sub_floor (s x)])
  by_cases hA : ∀ x ∈ S, l < Int.fract (s x)
  · exact Or.inr fun x hx => saw_d2 (f0 x hx) (hA x hx)
  left
  push_neg at hA
  obtain ⟨a, ha, la⟩ := hA
  have la := lt_of_le_of_ne la (fl a ha)
  intro b hb
  refine saw_d1 (f0 b hb) (lt_of_not_ge fun lb => ?_)
  have hit := fun x (hx : x ∈ S) y (hy : y ∈ S) => hS.intermediate_value hx hy hs.continuousOn
  have ea := Int.self_sub_floor (s a); have eb := Int.self_sub_floor (s b)
  have pa := Int.fract_nonneg (s a); have pb := Int.fract_nonneg (s b)
  have qa := Int.fract_lt_one (s a); have qb := Int.fract_lt_one (s b)
  rcases lt_trichotomy ⌊s a⌋ ⌊s b⌋ with h | h | h
  · have h' : (⌊s a⌋ : ℝ) + 1 ≤ ⌊s b⌋ := by exact_mod_cast h
    obtain ⟨z, hz, e⟩ := hit a ha b hb ⟨by linarith, by linarith⟩ (a := (⌊s b⌋ : ℝ))
    exact h1 z hz _ e
  · have h' : (⌊s a⌋ : ℝ) = ⌊s b⌋ := by rw [h]
    obtain ⟨z, hz, e⟩ := hit a ha b hb ⟨by linarith, by linarith⟩ (a := (⌊s b⌋ : ℝ) + l)
    exact h2 z hz _ e
  · have h' : (⌊s b⌋ : ℝ) + 1 ≤ ⌊s a⌋ := by exact_mod_cast h
    obtain ⟨z, hz, e⟩ := hit b hb a ha ⟨by linarith, by linarith⟩ (a := (⌊s a⌋ : ℝ))
    exact h1 z hz _ e

def loC (q : Cu) : V3_D := fun i => (ix q i : ℝ) / 2 ^ q.1
def hiC (q : Cu) : V3_D := fun i => (ix q i + 1 : ℝ) / 2 ^ q.1
theorem dot_E3 (i : Fin 3) (x : V3_D) : dot3_D (E3 i) x = x i := by unfold dot3_D E3; rw [Finset.sum_eq_single i] <;> simp +contextual
theorem E3_le (i k : Fin 3) : |E3 i k| ≤ 1 := by unfold E3; rw [Pi.single_apply]; split_ifs <;> simp
/-- a subcube that is not extreme has distance at least its width from the faces -/
theorem inner {q c : Cu} {J : ℕ} (hJ : q.1 ≤ J) (hc : c ∈ desc q J) (h1 : ∀ i, c ∉ mt J (E3 i) (loC q i)) (h2 : ∀ i, c ∉ mt J (E3 i) (hiC q i - (2 ^ J)⁻¹)) {x : V3_D} (hx : x ∈ dyCube c) (i : Fin 3) :
    ((2 : ℝ) ^ J)⁻¹ ≤ x i - loC q i ∧ ((2 : ℝ) ^ J)⁻¹ ≤ hiC q i - x i := by
  obtain ⟨⟨ej, v⟩, sub⟩ := mem_desc.1 hc
  have n1 := not_mt ⟨ej, v⟩ (h1 i) (corner_mem c)
  have n2 := not_mt ⟨ej, v⟩ (h2 i) (corner_mem c)
  rw [dot_E3] at n1 n2
  have hx := mem_dy.1 hx i
  have e : ix q i = ix c i / 2 ^ (J - q.1) := by
    rw [← (mem_dy'.1 (sub (corner_mem c)) i).2, floor_desc hJ]; congr 1
    unfold corner; rw [ej, div_mul_cancel₀ _ (two_pos' _).ne', Nat.floor_natCast]
  unfold corner at n1 n2; unfold loC at *; unfold hiC at *
  rw [ej] at n1 n2 hx
  set D := 2 ^ (J - q.1) with hD
  have D0 : 0 < D := by positivity
  have pJ : (2 : ℝ) ^ J = 2 ^ q.1 * (D : ℝ) := by rw [hD]; push_cast; rw [← pow_add]; congr 1; omega
  have j0 := two_pos' q.1
  have J0 := two_pos' J
  have D0' : (0 : ℝ) < D := by exact_mod_cast D0
  have a1 : ix q i * D ≤ ix c i := by rw [e]; exact Nat.div_mul_le_self _ _
  have a2 : ix c i < (ix q i + 1) * D := by rw [e]; exact (Nat.div_lt_iff_lt_mul D0).1 (Nat.lt_succ_self _)
  have b1 : ix c i ≠ ix q i * D := fun h => n1 (by rw [h, pJ]; push_cast; field_simp)
  have b2 : ix c i + 1 ≠ (ix q i + 1) * D := fun h => n2 (by
    have h' : (ix c i : ℝ) = (ix q i + 1) * D - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast h
    rw [h', pJ]; field_simp)
  have c1 : ix q i * D + 1 ≤ ix c i := by omega
  have c2 : ix c i + 2 ≤ (ix q i + 1) * D := by omega
  have c1 : (ix q i : ℝ) * D + 1 ≤ ix c i := by exact_mod_cast c1
  have c2 : (ix c i : ℝ) + 2 ≤ (ix q i + 1) * D := by exact_mod_cast c2
  have k1 : (ix q i : ℝ) / 2 ^ q.1 = (ix q i * D) / 2 ^ J := by rw [pJ]; field_simp
  have k2 : (ix q i + 1 : ℝ) / 2 ^ q.1 = ((ix q i + 1) * D) / 2 ^ J := by rw [pJ]; field_simp
  rw [k1, k2, inv_eq_one_div]
  constructor
  · have : (ix q i * D + 1 : ℝ) / 2 ^ J ≤ ix c i / 2 ^ J := div_le_div_of_nonneg_right c1 J0.le
    rw [add_div] at this; linarith [hx.1]
  · have : (ix c i + 1 + 1 : ℝ) / 2 ^ J ≤ (ix q i + 1) * D / 2 ^ J := div_le_div_of_nonneg_right (by linarith) J0.le
    rw [add_div] at this; linarith [hx.2]
theorem ev_lt {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) (j : ℕ) : ∃ J ≥ j, C * rr ρ J ≤ ε := by
  have := (rr_tend hρ).const_mul C
  rw [mul_zero] at this
  obtain ⟨J, a, b⟩ := ((this.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop j)).exists
  exact ⟨J, b, a⟩
theorem sum_ite_card (S B : Finset Cu) [∀ p, Decidable (p ∈ B)] {a : ℝ} (ha : 0 ≤ a) : ∑ p ∈ S, (if p ∈ B then a else 0) ≤ B.card * a := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ha
  exact_mod_cast Finset.card_le_card fun p hp => by have := (Finset.mem_filter.1 hp).2; exact this

theorem lam {ρ : ℝ} (hρ : 0 < ρ) : ∀ (m j : ℕ) (ε : ℝ), 0 < ε → ∃ J ≥ j, ∀ q : Cu, q.1 = j → nb q → ∀ (W : Set V3_D) (M : ℝ), (∀ w ∈ W, ∀ i, |w i| ≤ M) → ∀ v ∈ Cm W m,
    Sol W (8 * M * m) ρ J q (fun _ => v) ε := by
  classical
  intro m
  induction m with
  | zero => exact fun j ε hε => ⟨j, le_rfl, fun q hj hq W M _ v hv => Sol.pu (by simp) hj.le hq hv (fun _ _ => rfl) hε.le⟩
  | succ m ih =>
    intro j ε hε
    obtain ⟨J1, hJ1, c1⟩ := ev_lt hρ 54 (show 0 < ε / 3 by linarith) j
    set N : ℤ := 3 * 2 ^ J1 + 1 with hN
    set nb2 : ℕ := (Finset.Icc (-N) N).card with hnb
    obtain ⟨J2, hJ2, c2⟩ := ev_lt hρ (nb2 * 18) (show 0 < ε / 3 by linarith) J1
    have p8 : (0 : ℝ) < 8 ^ J2 := by positivity
    set ε' := ε / 3 / 8 ^ J2 with hε'
    have e0 : 0 < ε' := by positivity
    obtain ⟨J3, hJ3, IH⟩ := ih J2 ε' e0
    refine ⟨J3, by omega, fun q hj hq W M hW v hv => ?_⟩
    obtain ⟨l, h0, h1, w, hw, w', hw', rfl⟩ := hv
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hW w hw 0)
    set d := w - w' with hd
    obtain ⟨ν, u1, u2, u3⟩ := exists_orth d
    have u4 : ∃ i, 1 / 2 ≤ |ν i| := by
      by_contra hn
      push_neg at hn
      have : ∀ i, ν i ^ 2 ≤ 1 / 4 := fun i => by rw [← sq_abs]; nlinarith [hn i, abs_nonneg (ν i)]
      unfold V3_D.sq at u1; rw [Fin.sum_univ_three] at u1; linarith [this 0, this 1, this 2]
    set δ : ℝ := ((2 : ℝ) ^ J1)⁻¹ with hδ
    have δ0 : 0 < δ := by positivity
    set V₁ := lamV l δ ν (loC q) (hiC q) d with hV
    have dM : ∀ i, |d i| ≤ 2 * M := fun i => by
      rw [hd, Pi.sub_apply]; refine (abs_sub _ _).trans ?_; linarith [hW w hw i, Cm_bd hW m w' hw' i]
    set B1 : Finset Cu := Finset.univ.biUnion fun i : Fin 3 => mt J1 (E3 i) (loC q i) ∪ mt J1 (E3 i) (hiC q i - (2 ^ J1)⁻¹) with hB1
    set B2 : Finset Cu := (Finset.Icc (-N) N).biUnion fun n => mt J2 ν (n * δ) ∪ mt J2 ν ((n + l) * δ) with hB2
    let e2 : Cu → ℝ := fun p => (if p ∈ B2 then cs ρ J2 else 0) + ε'
    let e1 : Cu → ℝ := fun c => (if c ∈ B1 then cs ρ J1 else 0) + ∑ p ∈ desc c J2, e2 p
    have e2n : ∀ p, 0 ≤ e2 p := fun p => add_nonneg (by split_ifs; exacts [cs_nn _ _, le_rfl]) e0.le
    have k0 : 0 ≤ 8 * M * (m : ℝ) := by positivity
    have hiv : ∀ i, hiC q i ≤ 1 := fun i => by
      unfold hiC; rw [div_le_one (two_pos' _)]; exact_mod_cast hq.1 i
    have main : Sol W (8 * M * m) ρ J3 q (fun x => (l • w + (1 - l) • w') + V₁ x) (∑ c ∈ desc q J1, e1 c) := by
      refine Sol.split k0 hq.1 (hj ▸ hJ1) fun c hc => ?_
      obtain ⟨⟨cj, cv⟩, cs1⟩ := mem_desc.1 hc
      by_cases hcB : c ∈ B1
      · refine Sol.exc k0 (by omega) cv ?_
        rw [cj]; simp only [e1, if_pos hcB]
        linarith [Finset.sum_nonneg fun p (_ : p ∈ desc c J2) => e2n p]
      have inn : ∀ x ∈ dyCube c, ∀ i, δ ≤ x i - loC q i ∧ δ ≤ hiC q i - x i := fun x hx i =>
        inner (hj ▸ hJ1) hc (fun i h => hcB (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ h⟩))
          (fun i h => hcB (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ h⟩)) hx i
      simp only [e1, if_neg hcB, zero_add]
      refine Sol.split k0 cv (cj ▸ hJ2) fun p hp => ?_
      obtain ⟨⟨pj, pv⟩, ps⟩ := mem_desc.1 hp
      by_cases hpB : p ∈ B2
      · refine Sol.exc k0 (by omega) pv ?_
        rw [pj]; simp only [e2, if_pos hpB]; linarith
      have pnb : nb p := nb_desc hq pv (by omega) (ps.trans cs1)
      -- no stripe plane meets `p`
      have off : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (∀ n ∈ Finset.Icc (-N) N, p ∉ mt J2 ν ((n + θ) * δ)) → ∀ x ∈ dyCube p, ∀ n : ℤ, dot3_D ν x / δ ≠ n + θ := by
        intro θ t0 t1 hh x hx n e
        have e' : dot3_D ν x = (n + θ) * δ := by rw [← e, div_mul_cancel₀ _ δ0.ne']
        have b : |dot3_D ν x| ≤ 3 := by
          unfold dot3_D; rw [Fin.sum_univ_three]
          have t : ∀ i, |ν i * x i| ≤ 1 := fun i => by
            rw [abs_mul]; exact mul_le_one₀ (u3 i) (abs_nonneg _) (abs_le.2 ⟨by linarith [(mem_dy'.1 hx i).1], (dy_lt1 pv hx i).le⟩)
          refine (abs_add_three _ _ _).trans ?_
          linarith [t 0, t 1, t 2]
        have b' : |dot3_D ν x / δ| ≤ 3 * 2 ^ J1 := by
          rw [abs_div, abs_of_pos δ0, hδ, div_inv_eq_mul]; exact mul_le_mul_of_nonneg_right b (two_pos' _).le
        rw [e] at b'
        have b' := abs_le.1 b'
        have r1 : (-N : ℝ) ≤ n := by rw [hN]; push_cast; linarith
        have r2 : (n : ℝ) ≤ N := by rw [hN]; push_cast; linarith
        exact not_mt ⟨pj, pv⟩ (hh n (Finset.mem_Icc.2 ⟨by exact_mod_cast r1, by exact_mod_cast r2⟩)) hx e'
      have o1 := off 0 le_rfl zero_le_one fun n hn h => hpB (Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_left _ (by rwa [add_zero] at h)⟩)
      have o2 := off l h0 h1 fun n hn h => hpB (Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_right _ h⟩)
      have eps : ε' ≤ e2 p := by simp only [e2, if_neg hpB, zero_add]; exact le_rfl
      rcases good_sigma (dy_conn p) ((dot_cont ν).div_const δ) (fun x hx n => by simpa using o1 x hx n) o2 with hs | hs
      · refine Sol.pu k0 (by omega) pnb hw (fun x hx => ?_) (e0.le.trans eps)
        show _ + V₁ x = w
        rw [hV, lamV_val h0 h1 δ0 u1 u2 (inn x (ps hx)) (hs x hx), hd]
        module
      · refine ((IH p pj pnb W M hW w' hw').mono le_rfl le_rfl eps).congr fun x hx => ?_
        show _ + V₁ x = w'
        rw [hV, lamV_val h0 h1 δ0 u1 u2 (inn x (ps hx)) (hs x hx), hd]
        module
    have cost : ∑ c ∈ desc q J1, e1 c ≤ ε := by
      have t1 : ∑ c ∈ desc q J1, e1 c ≤ B1.card * cs ρ J1 + ∑ p ∈ lev J2, e2 p := by
        simp only [e1]; rw [Finset.sum_add_distrib]
        exact add_le_add (sum_ite_card _ _ (cs_nn _ _)) (sum_desc_le e2n fun c hc => mem_lev.2 (mem_desc.1 hc).1)
      have t2 : ∑ p ∈ lev J2, e2 p ≤ B2.card * cs ρ J2 + 8 ^ J2 * ε' := by
        simp only [e2]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        refine add_le_add (sum_ite_card _ _ (cs_nn _ _)) (mul_le_mul_of_nonneg_right ?_ e0.le)
        exact_mod_cast card_lev J2
      have t3 : (B1.card : ℝ) * cs ρ J1 ≤ 54 * rr ρ J1 := by
        have : (B1.card : ℝ) ≤ ∑ i : Fin 3, (((mt J1 (E3 i) (loC q i)).card : ℝ) + (mt J1 (E3 i) (hiC q i - (2 ^ J1)⁻¹)).card) := by
          have := (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 3))) (t := fun i => mt J1 (E3 i) (loC q i) ∪ mt J1 (E3 i) (hiC q i - (2 ^ J1)⁻¹))).trans (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _)
          refine (Nat.cast_le (α := ℝ).2 this).trans (le_of_eq ?_)
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => Nat.cast_add _ _
        refine (mul_le_mul_of_nonneg_right this (cs_nn _ _)).trans ?_
        rw [Finset.sum_mul]
        have t : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (((mt J1 (E3 i) (loC q i)).card : ℝ) + (mt J1 (E3 i) (hiC q i - (2 ^ J1)⁻¹)).card) * cs ρ J1 ≤ 18 * rr ρ J1 := fun i _ => by
          have h2 : ∃ k, 1 / 2 ≤ |E3 i k| := ⟨i, by simp [E3]; norm_num⟩
          rw [add_mul]; linarith [mt_cost (E3_le i) h2 J1 (loC q i) ρ, mt_cost (E3_le i) h2 J1 (hiC q i - (2 ^ J1)⁻¹) ρ]
        refine (Finset.sum_le_sum t).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
      have t4 : (B2.card : ℝ) * cs ρ J2 ≤ nb2 * 18 * rr ρ J2 := by
        have : (B2.card : ℝ) ≤ ∑ n ∈ Finset.Icc (-N) N, (((mt J2 ν (n * δ)).card : ℝ) + (mt J2 ν ((n + l) * δ)).card) := by
          have := (Finset.card_biUnion_le (s := Finset.Icc (-N) N) (t := fun n => mt J2 ν (n * δ) ∪ mt J2 ν ((n + l) * δ))).trans (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _)
          exact_mod_cast this
        refine (mul_le_mul_of_nonneg_right this (cs_nn _ _)).trans ?_
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum (g := fun _ => 18 * rr ρ J2) fun n _ => ?_).trans ?_
        · rw [add_mul]; linarith [mt_cost u3 u4 J2 (n * δ) ρ, mt_cost u3 u4 J2 ((n + l) * δ) ρ]
        · rw [Finset.sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)
      have t5 : (8 : ℝ) ^ J2 * ε' = ε / 3 := by rw [hε']; field_simp
      linarith
    have fin := Sol.add (lamV_meas h0 h1 δ0 u3 d) (lamV_WZ h0 h1 δ0 u3 (fun i => div_nonneg (Nat.cast_nonneg _) (two_pos' _).le) hiv d) (lamV_bd h0 h1 δ0 u3 dM)
      (fun x hx => lamV_zero h0 h1 δ0 fun h => hx (mem_dy.2 fun i => ⟨(h i).1.le, (h i).2⟩)) main
    refine fin.mono (le_of_eq ?_) le_rfl cost
    push_cast; ring
#print axioms lam
end FH.K
