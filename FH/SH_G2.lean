/-
FH.SH_G2: **the fluxes and counts of one step for a field that varies on the internal faces** (`DatV`, `dataV`): `FH.QG.SH.data` with prescribed densities `t`; the correction is one constant `u e` on each internal quarter face. No axioms, no `sorry`.
-/
import FH.SH_G1
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- fluxes and counts within 4 of the density `t + u` -/
structure DatV (P : Params) (Q : Box) (lam : Record) (J : ℕ) (f : E12 → ℤ) (N : LE → ℕ → ℕ × ℕ → ℤ) (M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ) (t : E12 → ℕ → ℕ × ℕ → ℝ) (u : E12 → ℝ) (Y : ℝ) : Prop where
  bal : ∀ v, out f v = dem Q lam v
  aN : ∀ e, Addv (N e)
  aM : ∀ e, Addv (M e)
  rN : ∀ e, N e 0 (0, 0) = f (lE e)
  rM : ∀ e, M e 0 (0, 0) = f (2, e)
  bN : ∀ e j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N e j k : ℝ) - (t (lE e) j k + u (lE e)) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4
  bM : ∀ e j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(M e j k : ℝ) - P.ν * (mR Q j (e, k)).card - (t (2, e) j k + u (2, e)) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4
  u : ∀ e, |u e| ≤ (1 + 24 * Y) / (Q.s / 2) ^ 2
def UsV (P : Params) (t : E12 → ℕ → ℕ × ℕ → ℝ) (u : E12 → ℝ) : Prop := ∀ j k, Usm P fun e => t e j k + u e
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {r : ℝ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ} {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {t : E12 → ℕ → ℕ × ℕ → ℝ} {u : E12 → ℝ} {Y : ℝ}
theorem cnt_ofV (hd : D1 P c) (h : Wr P Q J r) (hb : Big Q) (D : DatV P Q lam J f N M t u Y) (hu : UsV P t u) : Cnt Q J (mM J M) := by
  intro q h1 h2
  obtain ⟨c1, c2⟩ := h.card hb h1 h2
  have a := D.bM q.1 J q.2 h1 h2
  rw [← h.e] at a
  have a := abs_le.1 a
  have b := abs_le.1 (ur h (hu J q.2) (2, q.1)).1
  have n := abs_le.1 hd.nu
  have b8 := h.B8; have r0 : 8192 ≤ r := by linarith [h.lo]
  have r2 : 8192 * 8192 ≤ r ^ 2 := by nlinarith
  have cc : (0:ℝ) ≤ (mR Q J q).card := Nat.cast_nonneg _
  have e : ((mM J M q : ℤ) : ℝ) = M q.1 J q.2 := rfl
  have e' : (mR Q J (q.1, q.2)).card = (mR Q J q).card := rfl
  rw [e'] at a
  rw [e, abs_le]
  have d1 : (P.ν - 1) * (mR Q J q).card ≤ 1 / 400 * (mR Q J q).card := by gcongr; linarith
  have d2 : -(1 / 400) * ((mR Q J q).card : ℝ) ≤ (P.ν - 1) * (mR Q J q).card := by gcongr; linarith
  constructor <;> linarith
/-- crossings of one tile -/
theorem lets_ofV (h : Wr P Q J r) (D : DatV P Q lam J f N M t u Y) (hu : UsV P t u) (b : E12 → ZMod 2) (τ : TI (2 ^ J)) : ((mkD J N b).lets τ).length ≤ P.B ^ 2 + 8 := by
  have a := D.bN τ.1 J (τ.2.1, τ.2.2) τ.2.1.2 τ.2.2.2
  rw [← h.e] at a
  have a := abs_le.1 a; have c := abs_le.1 (ur h (hu J (τ.2.1, τ.2.2)) (lE τ.1)).2
  have : ((N τ.1 J (τ.2.1, τ.2.2)).natAbs : ℝ) ≤ (P.B : ℝ) ^ 2 / 16 + 5 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_le]; constructor <;> linarith
  have hh : ((N τ.1 J (τ.2.1, τ.2.2)).natAbs : ℝ) ≤ ((P.B ^ 2 + 6 : ℕ) : ℝ) := by push_cast; nlinarith [sq_nonneg (P.B : ℝ)]
  have : (N τ.1 J (τ.2.1, τ.2.2)).natAbs ≤ P.B ^ 2 + 6 := by exact_mod_cast hh
  exact (port_len _ _ _).trans (by simp only [mkD]; omega)
theorem slot_ofV (h : Wr P Q J r) (D : DatV P Q lam J f N M t u Y) (hu : UsV P t u) (b : E12 → ZMod 2) (hN : 2 * (P.B ^ 2 + 16) ≤ Pal.N) (κ : (mkD J N b).K) : slot _ κ < Pal.N := by
  have := lets_ofV h D hu b κ.1; have a := κ.2.2; have c := κ.1.1.1.2
  unfold slot; omega
theorem cardKV (h : Wr P Q J r) (D : DatV P Q lam J f N M t u Y) (hu : UsV P t u) (b : E12 → ZMod 2) : (Fintype.card (mkD J N b).K : ℝ) ≤ 8 * ((P.B : ℝ) ^ 2 + 8) * Q.s ^ 2 := by
  have e : Fintype.card (mkD J N b).K = ∑ τ : TI (2 ^ J), ((mkD J N b).lets τ).length := by
    rw [show Fintype.card (mkD J N b).K = Fintype.card (Σ τ : TI (2 ^ J), Fin ((mkD J N b).lets τ).length) from rfl, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun τ _ => Fintype.card_fin _
  have e2 : Fintype.card (mkD J N b).K ≤ 8 * (2 ^ J * 2 ^ J) * (P.B ^ 2 + 8) := by
    rw [e]
    refine (Finset.sum_le_sum fun τ _ => lets_ofV h D hu b τ).trans ?_
    rw [Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; apply le_of_eq; ring
  have b8 := h.B8; have r0 := h.lo
  have p : (0 : ℝ) < 2 ^ J := by positivity
  have hs : (2 : ℝ) ^ J ≤ Q.s := by
    have := h.e; rw [eq_div_iff p.ne'] at this; nlinarith
  have : (Fintype.card (mkD J N b).K : ℝ) ≤ ((8 * (2 ^ J * 2 ^ J) * (P.B ^ 2 + 8) : ℕ) : ℝ) := by exact_mod_cast e2
  refine this.trans ?_
  push_cast
  have : (2 : ℝ) ^ J * 2 ^ J ≤ Q.s ^ 2 := by rw [_root_.sq]; exact mul_le_mul hs hs p.le (p.le.trans hs)
  nlinarith [sq_nonneg (P.B : ℝ)]
theorem dataV (h : Big Q) (hR : Rg Q lam) (hs : 0 < Q.s) (hn : netCount Q lam = 0) {Y : ℝ} (ht : ∀ e j k, t e j k = (∑ c, t e (j + 1) (kid k c)) / 4) {τ : V8 → Face → ℝ} (hb : ∀ v, out (fun e => t e 0 (0, 0)) v = -(τ v (fx v) + τ v (fy v) + τ v (ft v)))
    (hY : ∀ v : V8, ∀ f, tch v f → |flux P Q lam (emb v ⟨f, 0, 0, 0⟩) - τ v f * (Q.s / 2) ^ 2| ≤ Y) (J : ℕ) :
    ∃ f N M u, DatV P Q lam J f N M t u Y := by
  classical
  have hw : 0 < (Q.s / 2) ^ 2 := by positivity
  let a₀ : E12 → ℝ := fun e => if e.1 = 2 then P.ν * (ch Q (e.2.1, e.2.2, 0)).sites.card else 0
  let a : E12 → ℝ := fun e => a₀ e + t e 0 (0, 0) * (Q.s / 2) ^ 2
  obtain ⟨f, f1, f2'⟩ := bal8 (dem Q lam) (dem_zero h hR hn) a
  have sc : ∀ v : V8, (ch Q (v.1, v.2.1, 0)).sites = (ch Q v).sites := fun v => by ext x; rw [mem_ch h, mem_ch h]
  have oa0 : ∀ v, out a₀ v = if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card) := fun v => by
    unfold out; simp only [a₀]
    rw [if_neg (show ¬ (0 : Fin 3) = 2 by decide), if_neg (show ¬ (1 : Fin 3) = 2 by decide), sc v]; simp
  have oa : ∀ v, out a v = (if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card)) - (τ v (fx v) + τ v (fy v) + τ v (ft v)) * (Q.s / 2) ^ 2 := fun v => by
    rw [← oa0]
    have : out a v = out a₀ v + out (fun e => t e 0 (0, 0)) v * (Q.s / 2) ^ 2 := by
      unfold out; simp only [a]; split_ifs <;> ring
    rw [this, hb]; ring
  have res : ∀ v, |(dem Q lam v : ℝ) - out a v| ≤ 3 * Y := fun v => by
    rw [oa, show (dem Q lam v : ℝ) - ((if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card)) - (τ v (fx v) + τ v (fy v) + τ v (ft v)) * (Q.s / 2) ^ 2) =
      -((flux P Q lam (emb v ⟨fx v, 0, 0, 0⟩) - τ v (fx v) * (Q.s / 2) ^ 2) + (flux P Q lam (emb v ⟨fy v, 0, 0, 0⟩) - τ v (fy v) * (Q.s / 2) ^ 2) + (flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩) - τ v (ft v) * (Q.s / 2) ^ 2)) from by
        have := dem_flux (P := P) h hR v; linear_combination this, abs_neg]
    have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
    have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
    have tt : tch v (ft v) := by unfold ft; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp [tch, h]
    have := abs_add_three (flux P Q lam (emb v ⟨fx v, 0, 0, 0⟩) - τ v (fx v) * (Q.s / 2) ^ 2) (flux P Q lam (emb v ⟨fy v, 0, 0, 0⟩) - τ v (fy v) * (Q.s / 2) ^ 2) (flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩) - τ v (ft v) * (Q.s / 2) ^ 2)
    linarith [hY v _ tx, hY v _ ty, hY v _ tt]
  have res' : ∀ e, |(f e : ℝ) - a e| ≤ 1 + 24 * Y := fun e => by
    refine (f2' e).trans ?_
    have := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V8)) => res v
    rw [Finset.sum_const, Finset.card_univ] at this
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  let u : E12 → ℝ := fun e => ((f e : ℝ) - a e) / (Q.s / 2) ^ 2
  let rf : E12 → ℕ → ℕ × ℕ → ℝ := fun e j k => (t e j k + u e) * (Q.s / 2 / 2 ^ j) ^ 2
  have hrf : ∀ e j k, rf e j k = ∑ c, rf e (j + 1) (kid k c) := fun e j k => by
    simp only [rf]; rw [← Finset.sum_mul, Finset.sum_add_distrib, ht e j k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rw [pow_succ (2 : ℝ) j]; have : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp; ring
  have le4 : ∀ {N : ℕ → ℕ × ℕ → ℤ} {x : ℝ} {g : ℕ → ℕ × ℕ → ℝ}, (∀ j k, 1 ≤ j → k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 2) → |(N 0 (0, 0) : ℝ) - g 0 (0, 0)| ≤ 4 →
      ∀ j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 4 := fun h h0 j k h1 h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨a, b⟩ := k; simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2; exact h0
    · exact (h j k hj h1 h2).trans (by norm_num)
  have uu : ∀ e, u e * (Q.s / 2) ^ 2 = f e - a e := fun e => div_mul_cancel₀ _ hw.ne'
  have r0 : ∀ e, rf e 0 (0, 0) = f e - a₀ e := fun e => by
    simp only [rf, pow_zero, div_one]; rw [add_mul, uu]; simp only [a]; ring
  have exN : ∀ e : LE, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (lE e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - (t (lE e) j k + u (lE e)) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    have ae : a₀ (lE e) = 0 := by
      simp only [a₀]; rw [if_neg]; unfold lE dE; simp only; split_ifs <;> decide
    have h0 : |((f (lE e) : ℤ) : ℝ) - 0 * (0 : ℝ) - 1 * rf (lE e) 0 (0, 0)| ≤ 4 := by
      rw [r0, ae]; simp
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 0 1 (fun _ _ => 0) (rf (lE e)) (fun _ _ => by simp) (hrf _) (f (lE e)) h0
    refine ⟨N, n1, n2, le4 (g := rf (lE e)) (x := 0) (fun j k a b c => by have := n3 j k a b c; simp only [zero_mul, sub_zero, one_mul] at this; exact this) ?_⟩
    rw [n1]; simpa using h0
  have exM : ∀ e : Fin 2 × Fin 2, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (2, e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - P.ν * (mR Q j (e, k)).card - (t (2, e) j k + u (2, e)) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    let act : ℕ → ℕ × ℕ → ℝ := fun j k => (mR Q j (e, k)).card
    have hact : ∀ j k, act j k = ∑ c, act (j + 1) (kid k c) := fun j k => by
      have := siteSum_kids (ch_lat h (e.1, e.2, 0)) (fun _ => 1) .tlo j k
      simpa [siteSum, act, mR] using this
    have h0 : |((f (2, e) : ℤ) : ℝ) - P.ν * act 0 (0, 0) - 1 * rf (2, e) 0 (0, 0)| ≤ 4 := by
      have : act 0 (0, 0) = (ch Q (e.1, e.2, 0)).sites.card := by simp only [act, mR]; rw [root_sites h _ _ rfl]
      rw [r0, this]; simp [a₀]
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 P.ν 1 act (rf (2, e)) hact (hrf _) (f (2, e)) h0
    refine ⟨N, n1, n2, fun j k a b => ?_⟩
    have := le4 (x := 0) (N := N) (g := fun j k => P.ν * act j k + rf (2, e) j k) (fun j k a b c => by have := n3 j k a b c; rwa [one_mul, sub_sub] at this) (by rw [n1, ← sub_sub]; rwa [one_mul] at h0) j k a b
    rwa [← sub_sub] at this
  choose N n1 n2 n3 using exN
  choose M m1 m2 m3 using exM
  refine ⟨f, N, M, u, f1, n2, m2, n1, m1, n3, m3, fun e => ?_⟩
  simp only [u]; rw [abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (res' e) hw.le
end FH.QG.SH
