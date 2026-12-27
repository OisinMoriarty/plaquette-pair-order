/-
FH.U_D1: Part D for Part F, repaired.
(1) `Core_split8` with `a ≤ h₀/4` (l. 3352-3354: the split is used for small `a` only; for `a ≤ 1` no regular faces exist), Operation A and `partD` redone (`partDR`).
(2) S-prior as the induction supplies it, for a state whose pressure datum `p'` is the pressure of the PREFIX (`DR.PresOk`), while Parts F, G, J write
the assertions with the exact pressure `p`; `|p'-p| ≤ C_p/D` costs `O(D²) = o(T)`.
(3) Markers of the exterior lie outside `Q`: removing them changes the log by at most `6ε₀·(area of ∂Q)` (l. 3576, Lemma B.7(1); proof: `mk_loss`).
Result `supplies_D`: `FH.U.Need_D_17/19/20` for all exteriors that can occur.
No axioms, no `sorry`.
-/
import FH.T_DF
import FH.U_FStmt
import FH.U_C11
import FH.BR_B71
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FH.DR
/-! ## Operation A -/
section OpA
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}
/-- REPAIRED `Core_split8`: imbalance `a ≤ h₀/4` -/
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
        ((rW i t).acts.Pairwise fun b b' => b.u.x = b'.u.x → (W i).s ^ (-Cm') ≤ |b.t - b'.t|)) ∧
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
    obtain ⟨hwf, hnet, hpar, hstd, hemb, hpl, hsite⟩ := hWt t ht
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
      (hsite.imp fun h1 h2 => hexp.trans (h1 h2))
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
/-- the assumptions left for Theorem D.14 -/
structure Asm14R (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  cP : ∃ qP, CPis c qP
  d7 : D7c P₀ c Pal
  loc : Core_loc P₀ c Pal
  d8A : D_8A P₀ c Pal
  split8 : Core_split8R P₀ c Pal
  d8' : D_8'_19 P₀ c Pal
  d12 : ∀ k, KOk P₀ c k → D_12 A G14 P₀ (c.kk k)
  shellB : Core_shellB A G14 P₀ c Pal
  cell : D_10_13 A G14 P₀ c
  d15 : D_15 (20 * P₀.σ)
  fill : Core_fill14 P₀ c Pal

/-- **D.14, D.17″, D.17, D.19 and D.20 from the assumptions left**, with one `k₀` and one `D_f⁰`. -/
theorem partDR (h14 : Asm14R A G14 P₀ c Pal) : ∃ k, KOk P₀ c k ∧ ∃ Df0,
    DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) ∧
    (Asm17 A G14 P₀ c Pal → DR.D_17''g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) ∧ DR.D_17g A P₀ (c.kk k) (OkAt G14 c k Df0) ∧
      (Asm19 P₀ c → DR.D_19g A P₀ (c.kk k) (OkAt G14 c k Df0))) ∧
    (Asm20 A G14 P₀ c Pal → DR.D_20g A P₀ (c.kk k) (OkAt G14 c k Df0)) := by
  have hA := OpA_of_citationsR h14.d8A h14.split8
  obtain ⟨k, hk, Df0, h⟩ := (D_14_of_citations h14.cP h14.d7 h14.loc hA (OpB_of_citations h14.d8' h14.d12 h14.shellB) h14.cell h14.d15 h14.fill).toDR
  have hOkM : ∀ S D, OkAt G14 c k Df0 S D → DR.MeasOk S.Φ := fun S D hO => hO.meas
  have hA1 := DR.opA1_of hA hk
  obtain ⟨cH, hcH, C₁, Cρ, h8⟩ := h14.d8'.at
  refine ⟨k, hk, Df0, h, fun h17 => ?_, fun h20 => D_20g_of_citations hcH hOkM h (h8 k hk) hA1 (h20.d18 k hk) (h20.coarse k Df0 hk)⟩
  obtain ⟨cper, hcper, C₃, Cq, h16⟩ := h17.d16 k Df0 hk h
  have hpp := D_17''g_of_citations hcH (c := c.kk k) h14.cP hOkM h (h8 k hk) hA1 ⟨cper, hcper, C₃, Cq, h16⟩ (h17.d17' k Df0 hk h) (h17.shell17 k Df0 hk)
  have h17g := DR.D_17g_of1 hOkM h hpp (DR.D8'v_of h14.d8' hk) hA1 (Core_grid17v_of hcper h16 h17.field (h17.ports k Df0 hk))
  exact ⟨hpp, h17g, fun h19 => D_19g_of_citations hcper hOkM h16 h19.e157 (h19.d18 k hk) h17g (h19.place k hk)⟩

end OpA

/-! ## Markers of the exterior -/
/-- the exterior without its markers -/
def plx : ExtM → ExtM | .open_ => .open_ | .cond h _ => .cond h []
theorem plx_plain (e : ExtM) : ExtM.plain (plx e) := by cases e <;> trivial
theorem plx_ok {e : ExtM} {Q : Box} {lam : Record} (h : FH.U.ExtOk e Q lam) : (toExt (plx e)).ok Q lam ∧ (plx e).fits Q lam := by
  cases e with
  | open_ => exact ⟨trivial, trivial⟩
  | cond h₀ m₀ => exact ⟨⟨h.1, h.2.1⟩, h.1⟩
theorem mk_cell {Φ : MPot} {ε : ℝ} (hΦ : FH.U.PotOkM ε Φ) {Q : Box} {m₀ : Marks} (hm : ∀ p ∈ m₀, ¬ (p.1 ∈ Q.sites ∧ Q.t0 ≤ p.2 ∧ p.2 ≤ Q.t1))
    {X : Finset Cell} (hX : Q.meets X) {y : History} (hne : Φ X y m₀ - Φ X y [] ≠ 0) : ∃ z ∈ BR.bdC Q, z ∈ X := by
  have hc : FH.B.Conn X := by
    by_contra hc
    exact hne (by rw [hΦ.conn X hc, hΦ.conn X hc, sub_zero])
  have hf : ∃ p ∈ m₀, (p.1, ⌊p.2⌋) ∈ X := by
    by_contra hf
    push_neg at hf
    refine hne (sub_eq_zero.2 (hΦ.reads X y y _ _ (fun _ _ => ⟨fun _ _ => rfl, rfl⟩) ?_))
    simpa [List.filter_eq_nil_iff] using hf
  obtain ⟨p, hp, hpX⟩ := hf
  obtain ⟨z, hz, cz⟩ := BR.cm_iff hX
  by_cases hb : BR.cm Q (p.1, ⌊p.2⌋)
  · refine ⟨_, Finset.mem_union_right _ (Finset.mem_product.2 ⟨hb.1, ?_⟩), hpX⟩
    have f1 := Int.floor_le p.2
    have f2 := Int.lt_floor_add_one p.2
    have b1 := hb.2.1; have b2 := hb.2.2
    simp only at b1 b2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : Q.t0 ≤ p.2
    · have h1 : Q.t1 < p.2 := not_le.1 fun h => hm p hp ⟨hb.1, h0, h⟩
      right; right
      have a1 : ⌊p.2⌋ < ⌈Q.t1⌉ := Int.lt_ceil.2 b2
      have a2 : ⌈Q.t1⌉ ≤ ⌊p.2⌋ + 1 := Int.ceil_le.2 (by push_cast; linarith)
      omega
    · left
      have a1 : ⌊p.2⌋ ≤ ⌊Q.t0⌋ := Int.floor_le_floor (not_le.1 h0).le
      have a2 : ⌊Q.t0⌋ < ⌊p.2⌋ + 1 := by rw [Int.floor_lt]; push_cast; exact b1
      omega
  · by_contra hcon
    push_neg at hcon
    have hpath := hc z hz _ hpX
    generalize ((p.1, ⌊p.2⌋) : Cell) = w at hpath hb hpX
    have : w ∈ X ∧ BR.cm Q w := by
      clear hb hpX
      induction hpath with
      | refl => exact ⟨hz, cz⟩
      | tail _ hab ih =>
        refine ⟨hab.1, ?_⟩
        by_contra hn
        exact hcon _ (BR.exit_bd ih.2 hn hab.2) ih.1
    exact hb this.2
/-- **removing the markers of the exterior** -/
theorem mk_loss {Φ : MPot} {ε : ℝ} (hΦ : FH.U.PotOkM ε Φ) (h0 : 0 ≤ ε) {Q : Box} (hl : 1 ≤ Q.len) {lam : Record} {e : ExtM} (he : FH.U.ExtOk e Q lam) (x : History) :
    |PhiOnM Φ Q e [] x - PhiOnM Φ Q (plx e) [] x| ≤ 6 * ε * B.bArea Q := by
  classical
  have ar : 0 ≤ B.bArea Q := by unfold B.bArea; have := Q.hlen; positivity
  cases e with
  | open_ => simp only [plx, sub_self, abs_zero]; positivity
  | cond h₀ m₀ =>
    haveI : FHGR.U.Item3 := ⟨fun _ => False, fun _ h => h.elim⟩
    obtain ⟨β, n1, n2⟩ := hΦ.norm
    have s := fun mk => (FHGR.U.inc_sum (v := fun X => Φ X (merge h₀ x) mk) (fun X => n1 X _ mk) n2 (BR.cellsOf Q) Q.meets fun X hX _ => BR.meets_cell hX).1
    have s3 := (FHGR.U.inc_sum (v := fun X => Φ X (merge h₀ x) m₀ - Φ X (merge h₀ x) []) (β := fun X => 2 * β X) (B := 2 * ε)
      (fun X => by have := abs_sub (Φ X (merge h₀ x) m₀) (Φ X (merge h₀ x) []); linarith [n1 X (merge h₀ x) m₀, n1 X (merge h₀ x) []])
      (fun z S hS => by
        have := n2 z S hS
        calc _ = 2 * ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ _ := by linarith)
      (BR.bdC Q) Q.meets fun X hX h => mk_cell hΦ he.2.2 hX h).2
    have e1 : (fun X => (if Q.meets X then Φ X (merge h₀ x) m₀ else 0) - if Q.meets X then Φ X (merge h₀ x) [] else 0) =
        fun X => if Q.meets X then Φ X (merge h₀ x) m₀ - Φ X (merge h₀ x) [] else 0 := by funext X; split <;> simp
    simp only [plx, PhiOnM, List.append_nil]
    rw [← (s m₀).tsum_sub (s []), e1]
    refine s3.trans ?_
    have := BR.bdC_card hl
    nlinarith
theorem mk_kernel {Φ : MPot} {ε : ℝ} (hΦ : FH.U.PotOkM ε Φ) (h0 : 0 ≤ ε) {Q : Box} (hl : 1 ≤ Q.len) {lam : Record} {e : ExtM} (he : FH.U.ExtOk e Q lam)
    (P : Params) (g : ℝ) (b : Fin 3 → ℝ) : Zo P g b Φ (plx e) Q lam ≤ er (Real.exp (6 * ε * B.bArea Q)) * Zo P g b Φ e Q lam :=
  kernelF_tail P g b (fun x => by have := (abs_le.1 (mk_loss hΦ h0 hl he x)).1; linarith) Q _ _ _ _

/-! ## S-prior with a shifted pressure datum -/
def setP (c : Case) (p : ℝ) : Case := { c with P := { c.P with p := p } }
/-- a sequence of Part F whose datum `p` differs by `C_p/D` from the one of the assertions -/
structure SqD (rk : RankRule) (X : Fixd) (Df1 Cp : ℝ) (c : ℕ → Case) : Prop where
  top : Tendsto (fun n => (c n).D) atTop atTop
  pri : ∀ n, ∃ p0, |(c n).P.p - p0| ≤ Cp / (c n).D ∧ FH.U.SPriorv rk X Df1 (setP (c n) p0)
  rate : ∀ n, B9 (c n).P (c n).D (c n).H (c n).Hact
  pos : ∀ n, (c n).H ≠ 0
theorem SqD.sub {rk X Df1 Cp} {c : ℕ → Case} (h : SqD rk X Df1 Cp c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : SqD rk X Df1 Cp (c ∘ φ) :=
  ⟨h.top.comp hφ, fun n => h.pri _, fun n => h.rate _, fun n => h.pos _⟩
theorem SqD.same {rk X Df1 Cp} {c : ℕ → Case} (h : SqD rk X Df1 Cp c) (n : ℕ) : SameP X.P₀ (c n).P := by obtain ⟨p0, -, h⟩ := h.pri n; exact h.old.same
/-- the constants of Part D fit those of Part F; `M_p` leaves room for the shift -/
structure CompatP (X : Fixd) (dc : DConst) (Df0 Cp : ℝ) : Prop where
  c : Compat X dc Df0
  mp : X.pst + X.Cst + Cp ≤ dc.Mp
/-- the assertions of Part F (with the losses of the change of prefix, repaired notions, up to the shift of `p`) as the four predicates of S-prior of Part D -/
def AFu (rk : RankRule) (X : Fixd) (Cp : ℝ) : PriorPreds where
  F S s := ∃ (Φ : MPot) (p0 : ℝ), S.Φ = (fun Y h => Φ Y h []) ∧ |S.P.p - p0| ≤ |Cp| / s ∧ FH.U.AssertFt rk X { S.P with p := p0 } S.Lam S.r₀ Φ (FH.U.τc s) s
  /- The marker potential in P is the same witness that satisfies C.11.
      This is given by `SPriorv.old.c11` on every side of the actual sequence. -/
  P S s := ∃ (Φ : MPot) (p0 : ℝ), S.Φ = (fun Y h => Φ Y h []) ∧ |S.P.p - p0| ≤ |Cp| / s ∧ FH.U.PotOkM S.P.ε₀ Φ ∧ FH.U.AssertPt rk X { S.P with p := p0 } S.Lam S.r₀ Φ (FH.U.τc s) s
  F1 S s := ∃ (Φ : MPot) (p0 : ℝ), S.Φ = (fun Y h => Φ Y h []) ∧ |S.P.p - p0| ≤ |Cp| / s ∧ FH.U.LowerAtt { S.P with p := p0 } Φ (FH.U.τc s) s X.Cadm
  C11 S _ := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ FH.U.PotOkM S.P.ε₀ Φ
theorem st_oku {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 Cp : ℝ} (hX : FixOk X) (hc : CompatP X dc Df0 Cp) {c : Case} {p0 : ℝ} (hCp : 0 ≤ Cp) (hD : 1 ≤ c.D)
    (hp : |c.P.p - p0| ≤ Cp / c.D) (h : FH.U.SPriorv rk X Df0 (setP c p0)) : StateOk X.P₀ dc (st c) := by
  have hε : 0 ≤ c.P.ε₀ := h.old.par.2.2.2.1
  have hsm : c.P.ε₀ ≤ 1 := h.old.c11.small
  have hCst : 0 < X.Cst := hX.pos.2.2.2.2.2.2.2.1
  obtain ⟨m1, m2, m3⟩ := h.old.std
  have hd := hc.c.d1
  have hsame : SameP X.P₀ c.P := h.old.same
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := id hsame
  have hν : |c.P.ν - 1| ≤ 1 / 400 := by
    have h1 : c.P.ε₀ ≤ Real.exp (-(4 * Df0 ^ 8)) := by
      refine h.old.par.2.2.2.2.1.trans (Real.exp_le_exp.2 ?_)
      have a1 : 0 ≤ Df0 := by linarith [hc.c.one]
      have a2 : Df0 ^ 4 ≤ c.Λ := (pow_le_pow_left₀ a1 h.df 4).trans h.old.par.2.1
      have a3 : (Df0 ^ 4) ^ 2 ≤ c.Λ ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
      change -(4 * c.Λ ^ 2) ≤ _
      nlinarith [a3]
    have h2 : |c.P.ν - 1| ^ 2 ≤ (1 / 400) ^ 2 := m2.trans ((mul_le_mul_of_nonneg_left h1 hCst.le).trans hc.c.df)
    exact le_of_sq_le_sq h2 (by norm_num)
  refine ⟨sameP_iff.1 hsame, expOk_of_fixOk hX hsame, ?_, potOk_of_M h.old.c11.toPotOkM, ⟨fun s => h.old.c11.empty s [], fun Y hY s => h.old.c11.conn Y hY s []⟩, ?_, ?_, ?_, hε⟩
  · have b1 := hd.h0pos; have b2 := hd.C0pos; have b3 := hd.h0le; have b4 := hd.hh; have b5 := hd.hB; have b6 := hd.cB
    have b7 := hd.BcP; have b8 := hd.Bdy; have b9 := hd.k0
    simp only at b1 b2 b3 b4 b5 b6 b7 b8 b9
    rw [← e7] at b1 b3 b4 b6
    rw [← e8] at b2
    rw [← e9] at b5 b6 b7 b8 b9
    exact ⟨b1, b2, hd.hspos, hd.Cra1, hd.Cgen6, b3, hν, b4, b5, b6, b7, hd.cPb, b8, b9, hd.gap, hd.sep⟩
  · exact m1.trans (mul_le_mul_of_nonneg_right hc.c.cμ hε)
  · exact m2.trans (mul_le_mul_of_nonneg_right hc.c.cμ hε)
  · have hp' := hX.pos.2.2.2.2.2.2.2.2
    have h3 : X.Cst * c.P.ε₀ ≤ X.Cst := mul_le_of_le_one_right hCst.le hsm
    have m3' : |p0 - X.pst| ≤ X.Cst * c.P.ε₀ := m3
    have h5 : Cp / c.D ≤ Cp := div_le_self hCp hD
    have h4 : |c.P.p| ≤ |c.P.p - p0| + |p0 - X.pst| + |X.pst| := by
      have a := abs_add_le (c.P.p - p0) (p0 - X.pst); have b := abs_add_le (c.P.p - p0 + (p0 - X.pst)) X.pst
      rw [show c.P.p - p0 + (p0 - X.pst) + X.pst = c.P.p by ring] at b; linarith
    rw [abs_of_pos hp'] at h4
    exact h4.trans (by linarith [hc.mp])
theorem st_prioru {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 Cp : ℝ} (hc : CompatP X dc Df0 Cp) (hg : 0 < X.cgap) {c : Case} {p0 : ℝ} (hCp : 0 ≤ Cp) (hD : 1 ≤ c.D)
    (hp : |c.P.p - p0| ≤ Cp / c.D) (h : FH.U.SPriorv rk X Df0 (setP c p0)) : SPrior_D (AFu rk X Cp) dc (st c) c.D where
  sides s h1 h2 := by
    rw [hc.c.cg] at h2
    have d1 : 1 ≤ c.Df := h.old.par.1
    have s0 : 0 < s := by have : 3 / 2 * c.Df ≤ s := h1; linarith
    have hp' : |c.P.p - p0| ≤ |Cp| / s := by
      rw [abs_of_nonneg hCp]
      exact hp.trans (div_le_div_of_nonneg_left hCp s0 (by nlinarith))
    exact ⟨⟨c.Φ, p0, rfl, hp', h.old.F s h1 h2⟩, ⟨c.Φ, p0, rfl, hp', h.old.c11, h.old.P s h1 h2⟩, ⟨c.Φ, p0, rfl, hp', h.old.L s h1 h2⟩, ⟨c.Φ, rfl, h.old.c11⟩⟩
  df := h.old.par.1
  lam := h.old.par.2.1
  r0 := h.old.par.2.2.1
  e0 := by have := h.old.par.2.2.2.2.1; simpa [st, neg_mul, setP] using this
  e1 := h.old.par.2.2.2.2.2
def runOfu {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 Cp : ℝ} (hX : FixOk X) (hc : CompatP X dc Df0 Cp) (hCp : 0 ≤ Cp) {c : ℕ → Case} (h : SqD rk X Df0 Cp c)
    (h1 : ∀ n, 1 ≤ (c n).D) : Run (AFu rk X Cp) X.P₀ dc where
  S n := st (c n)
  D n := (c n).D
  ok n := by obtain ⟨p0, a, b⟩ := h.pri n; exact st_oku hX hc hCp (h1 n) a b
  prior n := by obtain ⟨p0, a, b⟩ := h.pri n; exact st_prioru hc hX.gap.1 hCp (h1 n) a b
  one := h1
  top := h.top

section main
variable {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 : ℝ} {Cp : ℝ} {Ok : State → ℝ → Prop}
  (hX : FixOk X) (hc : CompatP X dc Df0 Cp) (hCp : 0 ≤ Cp) {c : ℕ → Case} (h : SqD rk X Df0 Cp c) (hOk : ∀ n, Ok (st (c n)) (c n).D)
include hX hc hCp h hOk

theorem need17u_of_D (h17 : DR.D_17g (AFu rk X Cp) X.P₀ dc Ok) {qj q} (hq : DensC dc.str c qj q) : Need17k dc.k₀ c q := by
  intro A₅ Csep k₀ Q w ext l hk hpl hok hQ hfl hadd h14 htot y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  have hexp : ∀ n, ExpOk (c n).P := fun n => expOk_of_fixOk hX (h.same n)
  let R := runOfu hX hc hCp (h.sub hsh) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hadd' : Additive l := add_iff.1 hadd
  have amp_eq : ∀ n, amp (c (n + n0)).P ⊤ (c (n + n0)).D = (c (n + n0)).D ^ (-(c (n + n0)).P.γ) := fun n =>
    amp_top' (hexp _).p1pos (by linarith [(hexp (n + n0)).θpos, (hexp (n + n0)).θγ]) (by linarith [hn0 (n + n0) (by omega)])
  have key := h17 R (fun n => hOk _) qj q (hq.sub hsh) (fun n => Q (n + n0)) (fun n => w (n + n0)) (fun n => toExt (ext (n + n0))) A₅ Csep l ?_ ?_ ?_ htot y ?_
  · refine ev_shift n0 ?_
    filter_upwards [key] with n hn
    rw [zo_eq _ _ _ _ _ _ (hpl _)]
    have e : TT (c (n + n0)).P ⊤ (c (n + n0)).D = TR (R.S n).P (R.D n) := by
      unfold TT TR aR; rw [amp_eq]; rfl
    rw [e]; exact hn
  · intro n
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hQ (n + n0)
    exact ⟨b1, ⟨a1, a2.trans hk, a3.trans hk, a4.trans hk⟩, hok _⟩
  · exact fun n => ⟨(hQ (n + n0)).2.2.1, (hQ (n + n0)).2.2.2.1⟩
  · intro T hT
    have := (hfl T.f T.j T.k1 T.k2 hT.1 hT.2).comp hsh
    refine this.congr fun n => ?_
    simp only [Function.comp, Case.a, amp_eq]; rfl
  · rw [e155 q hadd' htot, ← cost_eq q ⊤ hadd']; exact hy

theorem need19u_of_D (h19 : DR.D_19g (AFu rk X Cp) X.P₀ dc Ok) {qj q} (hq : DensC dc.str c qj q) : Need19k c q := by
  intro ℓ Q w ext l hpl hok hℓ hlam hQ hfl hadd h14 y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  let R := runOfu hX hc hCp (h.sub hsh) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hfin : ∀ n, (c n).Hact ≠ ⊤ := fun n => ((h.rate n).2.trans_lt (lt_top_iff_ne_top.2 (hQ n).1)).ne
  have key := h19 R (fun n => hOk _) qj q (hq.sub hsh) (fun n => (c (n + n0)).H) (fun n => (c (n + n0)).Hact) ℓ (fun n => Q (n + n0)) (fun n => w (n + n0))
    (fun n => toExt (ext (n + n0))) l (fun n => ⟨(hQ _).1, h.pos _, Or.inl ⟨(hQ _).1, h.rate _⟩⟩) (pos_iff_ne_zero.2 hℓ) (hlam.comp hsh)
    (fun n => ⟨(hQ _).2.2.2.1, (hQ _).2.2.1, hok _⟩) (fun n => ⟨(hQ _).2.1, (hQ _).2.2.2.2.1⟩)
    (fun T hT => (hfl T.f T.j T.k1 T.k2 hT.1 hT.2).comp hsh)
  refine ev_shift n0 ?_
  filter_upwards [key y (by rw [← cost_eq q ℓ (add_iff.1 hadd)]; exact hy)] with n hn
  rw [zo_eq _ _ _ _ _ _ (hpl _)]
  exact move_pin (hfin _) hn

theorem need20u_of_D (h20 : DR.D_20g (AFu rk X Cp) X.P₀ dc Ok) : Need20k c := by
  intro hlam Q w ext hpl hok hQ y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  let R := runOfu hX hc hCp (h.sub hsh) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hfin : ∀ n, (c n).Hact ≠ ⊤ := fun n => ((h.rate n).2.trans_lt (lt_top_iff_ne_top.2 (hQ n).1)).ne
  have key := h20 R (fun n => hOk _) (fun n => (c (n + n0)).H) (fun n => (c (n + n0)).Hact) (fun n => Q (n + n0)) (fun n => w (n + n0))
    (fun n => toExt (ext (n + n0))) (fun n => ⟨(hQ _).1, h.pos _, Or.inl ⟨(hQ _).1, h.rate _⟩⟩) (hlam.comp hsh)
    (fun n => ⟨(hQ _).2.2.2.1, (hQ _).2.2.1, hok _⟩) (fun n => ⟨(hQ _).2.1, (hQ _).2.2.2.2.1⟩) y hy
  refine ev_shift n0 ?_
  filter_upwards [key] with n hn
  rw [zo_eq _ _ _ _ _ _ (hpl _)]
  exact move_pin (hfin _) hn
end main
end FH.T.U
#print axioms FH.T.U.partDR
#print axioms FH.T.U.mk_loss
#print axioms FH.T.U.need17u_of_D
#print axioms FH.T.U.need19u_of_D
#print axioms FH.T.U.need20u_of_D
