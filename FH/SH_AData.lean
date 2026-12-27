/-
  Data for a controlled split. The per-face integer subdivisions use
  the D.6 construction from Q_Data, with the constrained cube flow.
-/
import FH.SH_ABalance
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin FH.QG.SH.B Finset
variable {P : Params} {Q : Box} {lam : Record} {v : V8} {Y : ℝ}

def bias (P : Params) (Q : Box) (e : E12) : ℝ :=
  if e.1 = 2 then P.ν * (ch Q (e.2.1, e.2.2, 0)).sites.card else 0
def quarter (v : V8) (f : Face) := emb v ⟨f,0,0,0⟩

theorem residual (h : Big Q) (hR : Rg Q lam)
    (hY : ∀ f, tch v f → |flux P Q lam (quarter v f)| ≤ Y) :
    |(dem Q lam v : ℝ) - out (bias P Q) v| ≤ 3 * Y := by
  have same : (ch Q (v.1, v.2.1, 0)).sites = (ch Q v).sites := by ext x; rw [mem_ch h, mem_ch h]
  have oa : out (bias P Q) v =
      if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card) := by
    unfold out; simp only [bias]
    rw [if_neg (show ¬ (0 : Fin 3) = 2 by decide), if_neg (show ¬ (1 : Fin 3) = 2 by decide), same]; simp
  rw [oa, SH.dem_flux h hR v, abs_neg]
  have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
  have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
  have tt : tch v (ft v) := by unfold ft; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp [tch, h]
  exact (abs_add_three _ _ _).trans (by
    unfold quarter at hY
    linarith only [hY _ tx, hY _ ty, hY _ tt])

theorem data (g : Face) (h : Big Q) (hR : Rg Q lam) (hs : 0 < Q.s) (hn : netCount Q lam = 0)
    (hY : ∀ v : V8, ∀ f, tch v f → |flux P Q lam (quarter v f)| ≤ Y) (J : ℕ) :
    ∃ f N M u, Dat P Q lam J f N M u Y ∧ Controlled g (dem Q lam) (bias P Q) f ∧
      ∀ e, |u e| = |(f e : ℝ) - bias P Q e| / (Q.s / 2) ^ 2 := by
  classical
  have hw : 0 < (Q.s / 2) ^ 2 := by positivity
  let a := bias P Q
  obtain ⟨f, hc⟩ := constrained g (dem Q lam) (SH.dem_zero h hR hn) a
  have res' (e) : |(f e : ℝ) - a e| ≤ 1 + 24 * Y := by
    refine (hc.gross e).trans ?_
    have hh := sum_le_sum fun v (_ : v ∈ (univ : Finset V8)) => residual h hR (hY v)
    rw [sum_const, card_univ] at hh
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hh
    push_cast at hh
    linarith only [hh]
  let u : E12 → ℝ := fun e => ((f e : ℝ) - a e) / (Q.s / 2) ^ 2
  let rf : ℕ → ℕ × ℕ → ℝ := fun j _ => (Q.s / 2 / 2 ^ j) ^ 2
  have hrf : ∀ j k, rf j k = ∑ c, rf (j + 1) (kid k c) := fun j k => by
    simp only [rf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rw [pow_succ (2 : ℝ) j]; have : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp; try norm_num
    try ring
  have le4 : ∀ {N : ℕ → ℕ × ℕ → ℤ} {x : ℝ} {g : ℕ → ℕ × ℕ → ℝ}, (∀ j k, 1 ≤ j → k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 2) → |(N 0 (0, 0) : ℝ) - g 0 (0, 0)| ≤ 4 →
      ∀ j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 4 := fun h h0 j k h1 h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨a, b⟩ := k; simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2; exact h0
    · exact (h j k hj h1 h2).trans (by norm_num)
  have uu : ∀ e, u e * (Q.s / 2) ^ 2 = f e - a e := fun e => div_mul_cancel₀ _ hw.ne'
  have exN : ∀ e : LE, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (lE e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - u (lE e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    have ae : a (lE e) = 0 := by
      simp only [a, bias]; rw [if_neg]; unfold lE dE; simp only; split_ifs <;> decide
    have h0 : |((f (lE e) : ℤ) : ℝ) - 0 * (0 : ℝ) - u (lE e) * rf 0 (0, 0)| ≤ 4 := by
      simp only [rf, pow_zero, div_one]; rw [uu, ae]; simp
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 0 (u (lE e)) (fun _ _ => 0) rf (fun _ _ => by simp) hrf (f (lE e)) h0
    refine ⟨N, n1, n2, le4 (x := 0) (fun j k a b c => by have := n3 j k a b c; simp only [zero_mul, sub_zero] at this; exact this) ?_⟩
    rw [n1]; simpa [rf] using h0
  have exM : ∀ e : Fin 2 × Fin 2, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (2, e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - P.ν * (mR Q j (e, k)).card - u (2, e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    let act : ℕ → ℕ × ℕ → ℝ := fun j k => (mR Q j (e, k)).card
    have hact : ∀ j k, act j k = ∑ c, act (j + 1) (kid k c) := fun j k => by
      have := siteSum_kids (ch_lat h (e.1, e.2, 0)) (fun _ => 1) .tlo j k
      simpa [siteSum, act, mR] using this
    have h0 : |((f (2, e) : ℤ) : ℝ) - P.ν * act 0 (0, 0) - u (2, e) * rf 0 (0, 0)| ≤ 4 := by
      have : act 0 (0, 0) = (ch Q (e.1, e.2, 0)).sites.card := by simp only [act, mR]; rw [root_sites h _ _ rfl]
      simp only [rf, pow_zero, div_one]; rw [uu, this]; simp [a, bias]
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 P.ν (u (2, e)) act rf hact hrf (f (2, e)) h0
    refine ⟨N, n1, n2, fun j k a b => ?_⟩
    have := le4 (x := 0) (N := N) (g := fun j k => P.ν * act j k + u (2, e) * rf j k) (fun j k a b c => by have := n3 j k a b c; rwa [sub_sub] at this) (by rw [n1, ← sub_sub]; exact h0) j k a b
    rwa [← sub_sub] at this
  choose N n1 n2 n3 using exN
  choose M m1 m2 m3 using exM
  refine ⟨f, N, M, u, ⟨hc.bal, n2, m2, n1, m1, n3, m3, fun e => ?_⟩, hc, fun e => ?_⟩
  · simp only [u]; rw [abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right (res' e) hw.le
  · simp only [u]; rw [abs_div, abs_of_pos hw]

#print axioms data
end FH.QG.SH.A
