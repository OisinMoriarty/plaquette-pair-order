/-
FH.SH_D20: **Lemma D.20** (l. 3502-3515 of v27) in the form `DR.D_20g`, from Theorem D.14 (P5) and the corrected Lemma D.8′ only: the pins, the adjusted record, the coarse grid with gluing and Lemma D.18 are proved. `Core_coarse20` is not used.
Added hypotheses: `Supp Φ` and a palette with room (`Pal.Fits`, `2(B²+16) ≤ Pal.N`). No axioms, no `sorry`.
-/
import FH.SH_Leaf
import FH.K_Pl
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}
/-- a coarse tile: `|F| ≤ aD²` (test 5) -/
theorem coarse_flux {P : Params} {H : ℝ≥0∞} {Q : Box} {lam : Record} {e : ℕ} (hexp : ExpOk P) (hd : D1 P c) (hu : ¬ Screened P H Q.s) (ha : Adm P H Q lam) (hD : 0 < Q.s) (hζ : Q.s ^ P.ζ ≤ Q.s / 2 ^ e) (hBs : (P.B : ℝ) ≤ Q.s) {T : Tile} (hT : T ∈ allTiles P.B Q) (hj : T.j = e) :
    |flux P Q lam T| ≤ amp P H Q.s * Q.s ^ 2 := by
  obtain ⟨h5, h6, -⟩ := ha.1.2.2.2.2.2.2 hu
  have hB : 0 < P.B := by have := B8 hd; have : (0:ℝ) < P.B := by linarith
                          exact_mod_cast this
  have hB0 : (0:ℝ) < P.B := by exact_mod_cast hB
  have a0 : 0 < amp P H Q.s := lt_of_lt_of_le (by positivity) (FH.amp_ge H Q.s)
  have T0 : 0 < TT P H Q.s := by unfold TT; positivity
  have w0 : ∀ T ∈ allTiles P.B Q, 0 < T.width Q := fun T hT => by have := width_ge hB hBs hT; linarith
  unfold test5 at h5
  rw [show (tol₀ P).A5 = 1 from rfl, div_le_one T0] at h5
  have h7 := (Finset.single_le_sum (f := fun T => (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 * hfun (flux P Q lam T / T.width Q ^ 2)) (fun T hT => by
    have := w0 T hT; have := hfun_nonneg (flux P Q lam T / T.width Q ^ 2); positivity) hT).trans h5
  have hw := w0 T hT
  have hwD : T.width Q ≤ Q.s := div_le_self hD.le (one_le_pow₀ (by norm_num))
  have g : ¬ Bad P P.h₀ Q lam T := fun hb => by
    have := h6.1 T hT hb; unfold Tile.width at this; rw [hj] at this; linarith
  have g1 : |flux P Q lam T / T.width Q ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < T.width Q ^ 2), div_le_one (by positivity)]
    refine (flux_le_of_good g).trans ?_
    have : P.h₀ * T.width Q ^ 2 ≤ 1 * T.width Q ^ 2 := by gcongr; linarith [hd.h0le]
    linarith
  simp only at h7
  rw [hfun_small g1] at h7
  have h8 : (1 : ℝ) ≤ (Q.s / T.width Q) ^ P.σ := Real.one_le_rpow (by rwa [one_le_div hw]) hexp.σpos.le
  have h9 : flux P Q lam T ^ 2 / T.width Q ≤ TT P H Q.s := by
    refine le_trans ?_ h7
    calc flux P Q lam T ^ 2 / T.width Q = 1 * T.width Q ^ 3 * (flux P Q lam T / T.width Q ^ 2) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  rw [div_le_iff₀ hw] at h9
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ TT P H Q.s * T.width Q := h9
    _ ≤ TT P H Q.s * Q.s := by gcongr
    _ = _ := by unfold TT; ring
set_option maxHeartbeats 1000000 in
/-- **the pins** (l. 3509: rounded coarse list, equal four-way splits, slots) -/
theorem pins {S : State} {H : ℝ≥0∞} {Q : Box} {lam : Record} {e : ℕ} {D₀ : ℝ} (hS : StateOk P₀ c S)
    (hpl : ∀ (Q : Box) (lam : Record), Q.IsCube → D₀ ≤ Q.s → WellFormed Q lam → test2 S.P (tol₀ S.P) Q lam → ∀ (n : Tile → ℕ) (sg : Tile → ℤ), (∀ A, sg A = 1 ∨ sg A = -1) →
      (∀ A ∈ tilesAt e, (n A : ℝ) ≤ 4 ^ (lastLevel S.P.B Q.s - e)) → ∃ (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ), PinSlots S.P c.Csep Q lam u f s ∧
      N = ∑ A ∈ tilesAt e, n A ∧ ∑ i, (u i).dn = ∑ A ∈ tilesAt e, sg A * n A ∧ ∀ t ∈ slotSet c.Csep Q s, ∀ T ∈ allTiles S.P.B Q,
        |((pinsOn u f t Q T).length : ℝ) - dyad e (fun A => (n A : ℝ)) T| ≤ 1 ∧ |(sumDn (pinsOn u f t Q T) : ℝ) - dyad e (fun A => ((sg A * n A : ℤ) : ℝ)) T| ≤ 1)
    (hD0 : D₀ ≤ Q.s) (hQ : Q.IsCube) (hu : ¬ Screened S.P H Q.s) (ha : Adm S.P H Q lam) (hbig : 2 * (S.P.B : ℝ) ≤ Q.s / 2 ^ e) (hζ : Q.s ^ S.P.ζ ≤ Q.s / 2 ^ e)
    (ht2 : 6 * (S.P.h₀ / 4 * (2 * S.P.B) ^ 2 + 1) * Q.s ^ 2 ≤ Q.s ^ (2 + 3 * S.P.σ)) (ht7 : S.P.h₀ ≤ S.P.C₀ * Q.s ^ (2 * S.P.σ))
    (h1 : 1 ≤ amp S.P H Q.s * Q.s ^ 2) (hκ : 12 * 16 ^ e * amp S.P H Q.s ≤ S.P.h₀ / 4) (hcap : 2 * amp S.P H Q.s * (4 * (S.P.B : ℝ) ^ 2 * 4 ^ e) ≤ 1) :
    ∃ (k : Tile → ℤ) (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ), PinSlots S.P c.Csep Q lam u f s ∧ (N : ℝ) ≤ 12 * 4 ^ e * (amp S.P H Q.s * Q.s ^ 2) ∧
      ∀ t ∈ slotSet c.Csep Q s, Pn S.P c H Q lam e k c.Csep u f s t := by
  classical
  have hb8 := B8 hS.d1
  have hD : 0 < Q.s := by
    by_contra hc; push_neg at hc
    have : Q.s / 2 ^ e ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  have hBs : (S.P.B : ℝ) ≤ Q.s := by have := div_le_self hD.le (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2 ^ e); linarith
  have hB0 : (0:ℝ) < S.P.B := by linarith
  have hlast : e ≤ lastLevel S.P.B Q.s := by
    have h1 := lt_two_pow_lastLevel (B := S.P.B) (Q := Q)
    have h2 := hbig
    rw [le_div_iff₀ (by positivity)] at h2
    rw [div_lt_iff₀ hB0] at h1
    have : (2 : ℝ) ^ e < 2 ^ lastLevel S.P.B Q.s := by
      by_contra hc; push_neg at hc
      have : 2 * (S.P.B : ℝ) * 2 ^ lastLevel S.P.B Q.s ≤ 2 * S.P.B * 2 ^ e := by gcongr
      linarith
    exact ((pow_lt_pow_iff_right₀ (by norm_num)).1 this).le
  have memA : ∀ A ∈ tilesAt e, A ∈ allTiles S.P.B Q := fun A hA => Finset.mem_biUnion.2 ⟨e, Finset.mem_range.2 (by omega), hA⟩
  have hfeet : FH.Fin.FeetOn Q lam := FH.Fin.feetOn_of_wf lam ha.1.1 fun a h => by rw [ha.1.2.1] at h; simp at h
  obtain ⟨k, k1, k2, -⟩ := FH.Fin.D_20_round (tilesAt e) (fun A => flux S.P Q lam A) (netCount Q lam) (FH.Fin.B11 hQ.1 S.P lam hfeet e)
  set M := amp S.P H Q.s * Q.s ^ 2 with hM
  have kb : ∀ A ∈ tilesAt e, ((k A).natAbs : ℝ) ≤ 2 * M := fun A hA => by
    have b1 := coarse_flux hS.exp hS.d1 hu ha hD hζ hBs (memA A hA) (mem_tilesAt_D.1 hA).1
    have b2 := k2 A hA
    have b3 : ((k A).natAbs : ℝ) = |(k A : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have b4 := abs_sub_abs_le_abs_sub (k A : ℝ) (flux S.P Q lam A)
    rw [abs_sub_comm] at b2
    rw [b3]; linarith
  let sg : Tile → ℤ := fun A => if 0 ≤ k A then 1 else -1
  have hsg : ∀ A, sg A = 1 ∨ sg A = -1 := fun A => by simp only [sg]; split_ifs <;> simp
  have hsk : ∀ A, sg A * ((k A).natAbs : ℤ) = k A := fun A => by simp only [sg]; split_ifs with h <;> omega
  have hcap' : ∀ A ∈ tilesAt e, ((k A).natAbs : ℝ) ≤ 4 ^ (lastLevel S.P.B Q.s - e) := fun A hA => by
    refine (kb A hA).trans ?_
    have e1 : (4 : ℝ) ^ lastLevel S.P.B Q.s = 4 ^ e * 4 ^ (lastLevel S.P.B Q.s - e) := by rw [← pow_add]; congr 1; omega
    have h11 := lt_two_pow_lastLevel (B := S.P.B) (Q := Q)
    rw [div_lt_iff₀ hB0] at h11
    have h12 : Q.s ^ 2 ≤ 4 * (S.P.B : ℝ) ^ 2 * (4 ^ e * 4 ^ (lastLevel S.P.B Q.s - e)) := by
      have e4 : (4 : ℝ) ^ lastLevel S.P.B Q.s = (2 ^ lastLevel S.P.B Q.s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [← e1, e4]
      calc Q.s ^ 2 ≤ (2 * 2 ^ lastLevel S.P.B Q.s * S.P.B) ^ 2 := by gcongr
        _ = _ := by ring
    have a0 : 0 < amp S.P H Q.s := lt_of_lt_of_le (by positivity) (FH.amp_ge H Q.s)
    have hp : (0 : ℝ) < 4 ^ (lastLevel S.P.B Q.s - e) := by positivity
    calc 2 * M ≤ 2 * (amp S.P H Q.s * (4 * (S.P.B : ℝ) ^ 2 * (4 ^ e * 4 ^ (lastLevel S.P.B Q.s - e)))) := by rw [hM]; gcongr
      _ = 2 * amp S.P H Q.s * (4 * (S.P.B : ℝ) ^ 2 * 4 ^ e) * 4 ^ (lastLevel S.P.B Q.s - e) := by ring
      _ ≤ 1 * 4 ^ (lastLevel S.P.B Q.s - e) := by gcongr
      _ = _ := one_mul _
  obtain ⟨N, u, f, s, hsl, hN, hdn, hcnt⟩ := hpl Q lam hQ hD0 ha.1.1 ha.1.2.2.2.1 (fun A => (k A).natAbs) sg hsg hcap'
  refine ⟨k, N, u, f, s, hsl, ?_, fun t ht => ⟨hS.exp, hS.d1, hQ, hu, ha, hsl, ht, k2, ?_, fun T hT => ?_, fun T hT => ?_, hbig, hζ, ht2, ht7⟩⟩
  · rw [hN]; push_cast
    refine (Finset.sum_le_card_nsmul _ _ (2 * M) kb).trans ?_
    rw [nsmul_eq_mul]
    have := card_tilesAt e
    calc _ ≤ 6 * 4 ^ e * (2 * M) := by gcongr
      _ = _ := by ring
  · rw [hdn, Finset.sum_congr rfl fun A _ => hsk A, k1]
  · have := (hcnt t ht T hT).2
    simp only [hsk] at this; exact this
  · have a1 := (abs_le.1 (hcnt t ht T hT).1).2
    have a2 := dyad_le (j₀ := e) (r := fun A => ((k A).natAbs : ℝ)) (M := 2 * M) (by positivity) (fun A hA => by rw [abs_of_nonneg (by positivity)]; exact kb A hA) (tileIdx_of_mem hT)
    have a3 := (abs_le.1 a2).2
    have e1 : 6 * 16 ^ e * (2 * M) / 4 ^ T.j = 12 * 16 ^ e * amp S.P H Q.s * T.width Q ^ 2 := by
      unfold Tile.width
      have : (4 : ℝ) ^ T.j = (2 ^ T.j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, hM]; field_simp; ring
    have e2 : 12 * 16 ^ e * amp S.P H Q.s * T.width Q ^ 2 ≤ S.P.h₀ / 4 * T.width Q ^ 2 := by gcongr
    linarith
end FH.QG.SH
