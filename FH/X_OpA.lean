/-
FH.X_OpA: Operation A, (D12), from the corrected `D_8A`. The proof is that of FH.U_D1.
No axioms, no `sorry`.
-/
import FH.U_D1
import FH.X_D8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH FH.DR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- `FH.D_8A` CORRECTED: all prescribed actions of `W` are half-actions; NEW: the palette gap `SiteGap` on the standard faces (D.5). Operation A has standard and inherited faces only (l. 3352), whose ports are half-actions; `RawBox`
does not exclude caps and added actions on the faces outside `I`, and nothing in the old form bounds their number or their effect on the charges. -/
def D_8A (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, ∀ k : ℝ, KOk P₀ c k → ∀ rs Cm : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB C : ℝ,
  ∀ (S : State), MOk P₀ (c.kk k) S →
  ∀ (W : Box) (lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha : ℝ) (ext : Ext),
    Near (c.kk k) W → rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    RawBox Pal S.P S.P.h₀ W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → rs / 2 ≤ T.width W → ¬ Bad S.P S.P.h₀ W lamW T) →
    (∀ T ∈ tilesAt (lastLevel S.P.B W.s), T.f ∈ I → (KP W lamW T : ℝ) ≤ Cm) →
    (∀ b ∈ lamW.acts, ∀ i ≤ 2 ^ lastLevel S.P.B W.s, W.s ^ (-Cm) ≤ |b.t - tplane W (lastLevel S.P.B W.s) i|) →
    (lamW.acts.Pairwise fun b b' => b.u.x = b'.u.x → W.s ^ (-Cm) ≤ |b.t - b'.t|) →
    (∀ b ∈ lamW.acts, b.kind = .half) → SiteGap Pal lamW I →
    ∃ R : RawDec, RawDecOk Pal S.P (c.kk k) S.P.h₀ rs C₁ Cρ W lamW I v Ha Ha Ha R ∧ DR.GlueDv S CB C₁ W lamW ext R ∧
      ∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
        lower (-C * (1 + Real.log W.s)) (Zfree S 0 e (R.T i) (R.recT i t))

/-- `FH.T.U.Core_split8R` with one more conclusion: the children have half-actions only (`InhPorts.half` for the inherited ones; ports of standard faces are half-actions) -/
def Core_split8R (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ k, KOk P₀ c k → ∀ Cm : ℝ, 0 ≤ Cm →
  ∃ Cm' Eg w₀ : ℝ, 0 ≤ Cm' ∧ 0 ≤ Eg ∧ ∀ (S : State), MOk P₀ (c.kk k) S → ∀ (Q : Box) (lam : Record) (a : ℝ) (ext : Ext),
  Near (c.kk k) Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam → InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ P₀.h₀ / 4 →
  ∃ (m : ℕ) (Sl : Set (Fin m → ℝ)) (W : Fin 8 → Box) (rW : Fin 8 → (Fin m → ℝ) → Record) (I : Fin 8 → Finset Face)
    (u : Fin 8 → Face → ℝ) (emb : Fin 8 → Tile → Tile), Sl.Nonempty ∧ ∑ i, (W i).vol = Q.vol ∧
    (∀ i, Near (c.kk k) (W i) ∧ (W i).s = Q.s / 2 ∧ (I i).Nonempty ∧
      (¬ (.x1lo ∈ I i ∧ .x1hi ∈ I i) ∧ ¬ (.x2lo ∈ I i ∧ .x2hi ∈ I i) ∧ ¬ (.tlo ∈ I i ∧ .thi ∈ I i)) ∧
      (∀ f ∉ I i, |u i f| ≤ C₅ * a + Cm' * (1 + Real.log Q.s) / Q.s) ∧
      ∀ t ∈ Sl, WellFormed (W i) (rW i t) ∧ netCount (W i) (rW i t) = 0 ∧ netParity (W i) (rW i t) = 0 ∧
        (∀ f ∉ I i, RegFace Pal S.P (W i) (rW i t) f (u i f)) ∧ RawEmb S.P.B Q lam (W i) (rW i t) (I i) (emb i) ∧
        (∀ b ∈ (rW i t).acts, ∀ j ≤ 2 ^ lastLevel S.P.B (W i).s,
          (W i).s ^ (-Cm') ≤ |b.t - tplane (W i) (lastLevel S.P.B (W i).s) j|) ∧
        ((rW i t).acts.Pairwise fun b b' => b.u.x = b'.u.x → (W i).s ^ (-Cm') ≤ |b.t - b'.t|) ∧ (∀ b ∈ (rW i t).acts, b.kind = .half) ∧ SiteGap Pal (rW i t) (I i)) ∧
    ∀ x : Fin 8 → ℝ, (∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e → lower (x i) (Zfree S 0 e (W i) (rW i t))) →
      lower (∑ i, x i - Eg * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2)) (Zfree S 0 ext Q lam)
set_option maxHeartbeats 1000000 in
/-- **Operation A from D.8 (with its terminals) and the split into eight children.** -/
theorem OpA_of_citationsR (h8 : D_8A P₀ c Pal) (hs : Core_split8R P₀ c Pal) : OpA_19 P₀ c Pal := by
  obtain ⟨cHA, hcHA, C₁, Cρ, h8⟩ := h8
  obtain ⟨C₅, hC₅, hs⟩ := hs
  by_cases hpos : 0 < P₀.h₀ ∧ 0 < c.hstar
  swap
  · refine ⟨1, one_pos, 1, one_pos, fun k _ Cm _ => ⟨0, 0, 0, le_rfl, le_rfl, fun S hS => absurd ⟨?_, hS.d1.hspos⟩ hpos⟩⟩
    rw [← hS.same.h₀]; exact hS.d1.h0pos
  obtain ⟨hh0, hst⟩ := hpos
  set K0 := |C₁| + |Cρ| with hK0
  set cH1 := min cHA (c.hstar / (2 * max c.Cra 1)) with hcH1
  have hmx : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcH1p : 0 < cH1 := lt_min hcHA (by positivity)
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨8 * K0 * (4 * C₅ ^ 2 + 24) + 1, by positivity, min (min 1 (P₀.h₀ / 4)) (cH1 / (2 * (C₅ + 1))),
    lt_min (lt_min one_pos (by positivity)) (by positivity), fun k hk Cm hCm => ?_⟩
  obtain ⟨Cm', Eg, w₁, hCm', hEg, hs⟩ := hs k hk Cm hCm
  set rs := max (max (2 * (P₀.B : ℝ)) 2) (max (2 * Cm) (2 * (36 * Cm / P₀.h₀) ^ 2)) with hrs
  set Cm2 := max Cm' ((1 + P₀.h₀) * (2 * (P₀.B : ℝ)) ^ 2 + Cm * (1 + 2 * P₀.B * Real.log (2 + 2 * P₀.B))) with hCm2
  have hrs1 : 2 * (P₀.B : ℝ) ≤ rs := (le_max_left _ _).trans (le_max_left _ _)
  have hrs2 : 2 ≤ rs := (le_max_right _ _).trans (le_max_left _ _)
  have hrs3 : 2 * Cm ≤ rs := (le_max_left _ _).trans (le_max_right _ _)
  have hrs4 : 2 * (36 * Cm / P₀.h₀) ^ 2 ≤ rs := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨CB, CT, h8⟩ := h8 k hk rs Cm2 hrs1
  set O1 := |C₁| * (2 * |c.Mp| * rs ^ 3 + |CT|) + |CB| + |C₁| with hO1
  have hrs0 : 0 ≤ rs := by linarith
  have hO10 : 0 ≤ O1 := by positivity
  refine ⟨36 * Cm' ^ 2 + 1 + 4000 * Cm ^ 2, 8 * O1 + Eg, max w₁ (max (2 * rs) ((6 * Cm' / cH1) ^ 2)), by positivity,
    by positivity, ?_⟩
  intro S hS Q lam a L ext hQ hB hw₀ hfit hI ha0 ha hL hrat
  have hd := hS.d1
  have hPB : S.P.B = P₀.B := hS.same.B
  have hPh : S.P.h₀ = P₀.h₀ := hS.same.h₀
  have hq1 := (le_max_left _ _).trans hw₀
  have hq2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hw₀
  have hq3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hw₀
  have ha1 : a ≤ 1 := ha.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : a ≤ S.P.h₀ / 4 := by rw [hPh]; exact ha.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : C₅ * a ≤ cH1 / 2 := by
    have h1 := ha.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨m, Sl, W, rW, I, u, emb, hSl, hvol, hW, hglue⟩ := hs S hS Q lam a ext hQ hB hq1 hfit hI ha0 (hPh ▸ ha2)
  set q := Q.s with hq
  have hqq : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨l0, l1, l2⟩ := one_log_sq hqq
  set Ha := C₅ * a + Cm' * (1 + Real.log q) / q with hHa
  have hHa0 : 0 ≤ Ha := by positivity
  have hHa1 : Ha ≤ cH1 := by
    have h1 : 6 * Cm' / cH1 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le hq3
    rw [div_le_iff₀ hcH1p] at h1
    have h2 : Cm' * (1 + Real.log q) / q ≤ cH1 / 2 := by
      rw [div_le_iff₀ hq0]
      have h3 := Real.sq_sqrt hq0.le
      have h4 := Real.sqrt_nonneg q
      calc _ ≤ Cm' * (3 * Real.sqrt q) := by gcongr
        _ = (6 * Cm') * Real.sqrt q / 2 := by ring
        _ ≤ (Real.sqrt q * cH1) * Real.sqrt q / 2 := by gcongr
        _ = cH1 / 2 * (Real.sqrt q ^ 2) := by ring
        _ = _ := by rw [h3]
    linarith
  have hB0 : 0 < S.P.B := by obtain ⟨i, hi⟩ := hd.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hB1 : (1 : ℝ) ≤ S.P.B := by exact_mod_cast hB0
  -- the eight children
  have hchild := hglue (fun i => S.P.p * (W i).vol - L * (K0 * (2 * Ha ^ 2 * (q / 2) ^ 3 + (q / 2) ^ 2 +
      (24 * a ^ 2 * (q / 2) ^ 3 + 4000 * Cm ^ 2 * (q / 2) ^ 2) + (q / 2) ^ (2 + 20 * S.P.σ))) -
      O1 * ((q / 2) ^ 2 * (1 + Real.log (q / 2)))) fun t ht i e he => by
    obtain ⟨hn, hWs, hIne, hopp, hu, hWt⟩ := hW i
    obtain ⟨hwf, hnet, hpar, hstd, hemb, hpl, hsite, hhalf, hgap⟩ := hWt t ht
    have hWB : (S.P.B : ℝ) ≤ (W i).s := by rw [hWs, hPB]; linarith
    have hW1 : 1 ≤ (W i).s := hB1.trans hWB
    have hgood : ∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → rs / 2 ≤ T.width (W i) → ¬ Bad S.P S.P.h₀ (W i) (rW i t) T := by
      intro T hT hTI hr hbad
      obtain ⟨e0, e1, -, e3, e4, e5, e6⟩ := hemb T hT hTI
      refine good_A hI hd.h0pos hd.six ha2 e0 ?_ ?_ (bad_of_raw e1 e3 e4 e5 e6 hbad)
      · rw [e3]; linarith
      · rw [e3]; exact stop_width hd.h0pos hCm (by linarith) (by rw [hPh]; linarith)
    have hfl : ∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → |flux S.P (W i) (rW i t) T| ≤
        a * T.width (W i) ^ 2 + Cm * (1 + T.width (W i) * Real.log (2 + T.width (W i))) := by
      intro T hT hTI
      obtain ⟨e0, e1, -, e3, e4, e5, e6⟩ := hemb T hT hTI
      rw [← (flux_of_raw e1 e4 e5 e6).1, ← e3]; exact hI.fl _ e0
    have hexp : (W i).s ^ (-Cm2) ≤ (W i).s ^ (-Cm') :=
      Real.rpow_le_rpow_of_exponent_le hW1 (neg_le_neg (le_max_left _ _))
    have h8' := h8 S hS (W i) (rW i t) (I i) (u i) Ha e hn (by rw [hWs]; linarith) he hIne
      ⟨hwf, hstd, hnet, hpar, hopp, fun T hT hTI => hgood T (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT⟩) hTI
        (by unfold Tile.width; rw [(mem_tilesAt_D.1 hT).1, pow_zero, div_one, hWs]; linarith)⟩
      hu (hHa1.trans (min_le_left _ _)) hgood ?_ (fun b hb j hj => hexp.trans (hpl b hb j hj))
      (hsite.imp fun h1 h2 => hexp.trans (h1 h2)) hhalf hgap
    · have := child_A hst hrs1 (by linarith) hS h8' hWB hHa0 (hHa1.trans (min_le_right _ _)) (by linarith : 0 ≤ L)
        hgood hfl (fun Q' lam' v' J e' h1 h2 h3 h4 h5 h6 h7 => hrat Q' lam' v' J e' h1 h2 (by linarith) h4 h5 h6 h7)
      rwa [hWs] at this
    · -- bounded elementary counts
      intro T hT hTI
      have hT' : T ∈ allTiles S.P.B (W i) := Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
      obtain ⟨e0, e1, -, e3, e4, e5, e6⟩ := hemb T hT' hTI
      have eK : KP (W i) (rW i t) T = KP Q lam (emb i T) := by unfold KP; rw [e4]
      have hwB : (S.P.B : ℝ) ≤ T.width (W i) := width_ge hB0 hWB hT'
      have hw2 : T.width (W i) ≤ 2 * P₀.B := by
        have h1 := lt_two_pow_lastLevel (B := S.P.B) (Q := W i)
        unfold Tile.width
        rw [(mem_tilesAt_D.1 hT).1, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by linarith)] at h1
        rw [← hPB]; linarith
      rw [eK]
      have hP0 : (0 : ℝ) ≤ P₀.B := by positivity
      by_cases hf : T.f.temporal = true
      · have : KP Q lam (emb i T) = 0 := by
          unfold KP onTile
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb hb'
          have := ((hI.wf b hb).2.2.2.1 (hI.half b hb)).1
          simp only [decide_eq_true_eq] at hb'
          rw [hb'.1, e1, hf] at this; simp at this
        rw [this]; push_cast; exact hCm'.trans (le_max_left _ _)
      · refine (hI.cnt _ e0 (by rw [e1]; simpa using hf)).trans (le_trans ?_ (le_max_right _ _))
        rw [e3]
        have h3 : 0 ≤ T.width (W i) := by linarith
        have h4 : 0 ≤ Real.log (2 + T.width (W i)) := Real.log_nonneg (by linarith)
        have h5 : a + 6 * ((S.P.B : ℝ) ^ 2)⁻¹ ≤ 1 + P₀.h₀ := by have s6 := hd.six; have p6 := hd.h0pos; rw [hPh] at s6 p6; linarith
        gcongr
  refine le_trans ?_ hchild
  rw [EReal.coe_le_coe_iff]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hvol, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  unfold errA
  have hσ := hS.exp.σpos
  exact arith_A (by linarith) hL hK00 hO10 hHa (by positivity)
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))

#print axioms OpA_of_citationsR
end FH.X
