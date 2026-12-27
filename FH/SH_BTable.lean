/-
  Operation B. Exact values of the block table and the shell tables
  obtained from the actual outer ports and the chosen repeatable cell.
-/
import FH.SH_BCell
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.QF FH.KG Finset
variable {k m : ℕ} {hm : 0 < m} {r : CellRec} {t t' : Fin r.n → ℝ}
  {Q : Box} {S : State} {Pal : Palette} {lam : Record} {CH a ε ω : ℝ} {v : V3_D}

theorem top_sites {f : Face} (hf : f.temporal = true) (Q : Box) :
    (⟨f, 0, 0, 0⟩ : Tile).sites Q = Q.sites := by
  classical
  exact filter_true_of_mem fun x hx => site_root f hf x hx

theorem tempor_empty {f : Face} (hf : f.temporal = true) (Q : Box) (r : CellRec)
    (t t' : Fin r.n → ℝ) : onTile Q (r.data t t') ⟨f, 0, 0, 0⟩ = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun b hb => ?_
  rw [decide_eq_true_eq]
  intro h
  have he : b.f.temporal = false := by
    rcases data_cases hb with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [CutEv.actHi, CutEv.fhi]; split <;> rfl
    · simp only [CutEv.actLo, CutEv.flo]; split <;> rfl
  have : b.f = f := h.1
  rw [this, hf] at he
  contradiction

theorem card_cut (m : ℕ) (hm : 0 < m) (y : Site × ℝ) :
    ((cutBox m hm y).sites.card : ℝ) = (m : ℝ)^2 := by
  simp [cutBox, Box.sites, Int.card_Ico, pow_two]

theorem charge_aim (hr : CellRecOk S CH a ε m hm v r) (d : Fin 3) :
    ((charge Letter.n m hm r d : ℤ) : ℝ) = aim S.P m a v d := by
  have g := geo_of hr
  have h := center_mem g
  have e := hr.sect _ h _ h (fh d)
  rw [aim]
  by_cases hd : d = 2
  · subst d
    change flux S.P (cutBox m hm r.y) (r.data (center r) (center r)) ⟨.thi, 0, 0, 0⟩ =
      a * v 2 * (m : ℝ)^2 at e
    simp only [flux, NP, top_sites (f := .thi) rfl, card_cut, tempor_empty (f := .thi) rfl,
      sumDn, List.map_nil, List.sum_nil, Int.cast_zero, sub_zero] at e
    rw [charge, if_pos rfl, if_pos rfl]
    change ((count (cutBox m hm r.y).sites (r.data (center r) (center r)).whi : ℤ) : ℝ) = _
    linarith only [e]
  · have hf : (fh d).temporal = false := by fin_cases d <;> simp [fh, Face.temporal] at hd ⊢
    have ev : (fh d).dot v = v d := by fin_cases d <;> rfl
    have e1 := charge_hi g h h Letter.n hd
    change sumDn _ = _ at e1
    rw [flux_lat _ _ _ hf, e1, Int.cast_neg, neg_neg, ev] at e
    rw [if_neg hd, add_zero]
    exact e

/-- The two tables use precisely the same inherited and block walls. -/
theorem tables (h : Outer S.P Q k m) (hk : 1 ≤ k) (hfit : Pal.Fits S.P.B) (hp : PortsB Pal S.P a ω k v Q lam)
    (hr : CellRecOk S CH a ε m hm v r) (ha : 0 ≤ a) (hw : 0 ≤ ω) :
    ∃ (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2),
    Matches (2 ^ k) (Bd Letter.n (coarse Q (2 ^ k) m) lam) (charge Letter.n m hm r) F ∧
    Matches (2 ^ k) (Bd Letter.par (coarse Q (2 ^ k) m) lam) (charge Letter.par m hm r) Fp ∧
    ∀ d u, incident (2 ^ k) d u →
      |(F d u : ℝ) - aim S.P m a v d| ≤ 1 + 36 * (2 ^ k : ℝ)^2 * (4 + ω * a * (m : ℝ)^2) := by
  have hn : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨F, hF, he⟩ := table_int hn _ (charge Letter.n m hm r) (h.sum_Z hfit hp.std)
    (δ := 4 + ω * a * (m : ℝ)^2) (by positivity)
    (fun d u hu hd => by rw [charge_aim hr]; exact h.bd_err hp d u hu hd)
  obtain ⟨Fp, hp'⟩ := table_par (n := 2 ^ k) (by positivity) _ (charge Letter.par m hm r) (h.sum_par hfit hp.std)
  exact ⟨F, Fp, hF, hp', fun d u hu => by simpa only [charge_aim hr, Nat.cast_pow, Nat.cast_ofNat] using he d u hu⟩

/-- A tolerance uniform over the finite set of mesh powers. -/
def tol (K : ℕ) : ℝ := 1 / (72 * 4 ^ K)
def threshold (K : ℕ) (κ : ℝ) : ℝ := (2 + 288 * 4 ^ K) / κ
theorem tol_pos (K : ℕ) : 0 < tol K := by unfold tol; positivity

theorem err_le {K : ℕ} {κ : ℝ} (hk : k ≤ K) (hκ : 0 < κ) (hm : (1 : ℝ) ≤ m)
    (hd : threshold K κ ≤ m) (hs : 0 < S.P.σ) (ha : κ * (m : ℝ) ^ (-γp S.P) ≤ a) :
    1 + 36 * (2 ^ k : ℝ)^2 * (4 + tol K * a * (m : ℝ)^2) ≤ a * (m : ℝ)^2 := by
  have hm0 : (0 : ℝ) < m := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hpow : (2 ^ k : ℝ)^2 ≤ 4 ^ K := by
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hk
  have hlow : 2 + 288 * (4 : ℝ)^K ≤ a * (m : ℝ)^2 := by
    unfold threshold at hd
    have hh : (m : ℝ)⁻¹ ≤ (m : ℝ)^(-γp S.P) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hm (by unfold γp; linarith)
    calc 2 + 288 * (4 : ℝ)^K ≤ (m : ℝ) * κ := (div_le_iff₀ hκ).1 hd
      _ = κ * (m : ℝ)⁻¹ * (m : ℝ)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh hκ.le).trans ha) (sq_nonneg _)
  calc _ ≤ 1 + 36 * (4 : ℝ)^K * (4 + tol K * a * (m : ℝ)^2) := by have := tol_pos K; gcongr
    _ = 1 + 144 * (4 : ℝ)^K + a * (m : ℝ)^2 / 2 := by unfold tol; field_simp; ring
    _ ≤ _ := by linarith only [hlow]

#print axioms charge_aim
#print axioms tables
#print axioms err_le
end FH.QG.SH.B
