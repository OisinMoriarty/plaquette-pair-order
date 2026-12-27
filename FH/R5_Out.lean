/-
FH.R5_Out: **Proposition C.10 for the definite prefix `prefB`, WITHOUT the hypothesis C.10** (`c10_B5`): from the constants of C.4 (`CstB5`), the class of the path model and Input C.0 (`InpB5`), C.11(d) (`CanB`), (LC) (`LCbr`). The sums over the fibres are those of FH.PB_Pref (copied: there they are stated
for `FH.BR.Pre`, whose clause `lab : Label.Ok` cannot hold; here for `Pre5`). `srcW_all`: with the source rule of the text in the base files the hypothesis `SrcW` of FH.PB_All is a theorem. No axioms, no `sorry`.
-/
import FH.R5_PM
import FH.PB_Pref
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.R5
open FH.C FH.HI FH.PA FH.PB
open FHG hiding Fld C17
open FH (AgreeOn)
section sums
variable {P : PM} {mG : MeasurableSpace (ML P)} {ok : Finset P.Cell → ML P → Prop} {g : ℝ} {agree : Finset P.Cell → P.Hist → P.Hist → Prop} {c : Cst} {R₀ : ℝ} {F₀ : Fam P g}
/-- the new functions at a fixed cell -/
theorem new_sum {i : ℕ} (p1 : Pre5 mG ok agree c R₀ (i + 1) (stage c R₀ F₀ (i + 1)).1 (stage c R₀ F₀ (i + 1)).2) (z : P.Cell) : open Classical in
    ∑' a : (Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).ι, (if z ∈ (Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).sup a then
      supN (c.del R₀ (i + 1)) ((Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).val a) else 0) ≤ er (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) := by
  classical
  set U := (stage c R₀ F₀ i).1
  set V := Vpot U (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i
  have C17' : FH.C.C17 c R₀ (i + 1) (U.add V) := p1.c17
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have h := C17' i (Nat.lt_succ_self i) z ((T.filter fun a => z ∈ V.sup a).map ⟨Sum.inr, Sum.inr_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨rfl, (Finset.mem_filter.1 hb).2⟩)
  rw [Finset.sum_map] at h
  rw [← Finset.sum_filter]
  exact h
/-- the old functions at a fixed cell -/
theorem old_sum (hc : c.Ok) (hR : 1 ≤ R₀) {i : ℕ} (p0 : Pre5 mG ok agree c R₀ i (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2) (z : P.Cell) : open Classical in
    ∑' a : (stage c R₀ F₀ i).1.ι, (if z ∈ (stage c R₀ F₀ i).1.sup a then supN (c.del R₀ (i + 1)) ((stage c R₀ F₀ i).1.val a) else 0) ≠ ⊤ := by
  classical
  set U := (stage c R₀ F₀ i).1
  have le : ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≤
      ∑ k ∈ Finset.range i, er (c.C4 * c.Rj R₀ k ^ 9 * Real.exp (-(c.lam R₀ k * 2 ^ k))) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range i) (g := U.gen)
      (fun a _ => Finset.mem_range.2 (p0.pot a).1)]
    refine Finset.sum_le_sum fun k hk => le_trans (Finset.sum_le_sum fun a ha => ?_) (p0.c17 k (Finset.mem_range.1 hk) z ((T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = k)
      fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩)
    have dk : c.del R₀ (i + 1) ≤ c.del R₀ (k + 1) := by
      have mono : ∀ n, c.del R₀ (k + 1 + n) ≤ c.del R₀ (k + 1) := fun n => by
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (FH.BR.del_anti hc hR (k + 1 + n)).trans ih
      have := mono (i - k); rwa [show k + 1 + (i - k) = i + 1 by have := Finset.mem_range.1 hk; omega] at this
    exact iSup_mono fun w => iSup_mono fun G => iSup_le fun y => le_iSup_of_le ⟨y.1, y.2.trans dk⟩ le_rfl
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) le
end sums
section diff
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {g : ℝ} {i : ℕ}
variable {mG : MeasurableSpace (ML (pmB d (Pm' D F q μ m) hor J))} {ok : Finset (pmB d (Pm' D F q μ m) hor J).Cell → ML (pmB d (Pm' D F q μ m) hor J) → Prop}
local notation "𝐜" => cq cst F q
local notation "KK" => Cst.C4 𝐜 * Cst.Rj 𝐜 q.R₀ i ^ 9 * Real.exp (-(Cst.lam 𝐜 q.R₀ i * 2 ^ i))
lemma all_le (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) : open Classical in
    ∑' a, (if ((VB D b cst F q μ m d J hor g i).sup a).Nonempty then NB D b cst F q μ m d J hor g i a else 0) ≤ ((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er KK := by
  classical
  refine (all_sum (P := pmB d (Pm' D F q μ m) hor J) (fun a => (VB D b cst F q μ m d J hor g i).sup a) _).trans ((Finset.sum_le_sum fun z _ => new_sum p1 z).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]; congr 2
  show Fintype.card ((Pl d × Fin J) × Option (Fin 3)) = _
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; ring
lemma AB_fin (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) : AB D b cst F q μ m d J hor g i T ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (le_trans (ENNReal.tsum_le_tsum fun a => ?_) (all_le p1))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hul_ne (h1 ▸ hT)) h2
  · exact zero_le _
  · exact zero_le _
/-- **one step of the prefix at a given image** -/
theorem valB_diff (hc : 𝐜.Ok) (hR : 1 ≤ q.R₀) (p0 : Pre5 mG ok agB 𝐜 q.R₀ i (stB D b cst F q μ m d J hor g i).1 (stB D b cst F q μ m d J hor g i).2)
    (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {Y : FH.C.Fld} (hy : ‖Y‖ ≤ 𝐜.del q.R₀ (i + 1))
    {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) (Pr : HB d J → Prop) (M : Finset (MkB d J)) :
    |valB D b cst F q μ m d J (i + 1) hor g Y T Pr M - valB D b cst F q μ m d J i hor g Y T Pr M| ≤ (AB D b cst F q μ m d J hor g i T).toReal := by
  classical
  unfold valB
  by_cases w : ∃ ω : HB d J, Pr ω
  swap
  · rw [dif_neg w, dif_neg w, sub_self, abs_zero]; exact ENNReal.toReal_nonneg
  rw [dif_pos w, dif_pos w]
  set ω := w.choose
  set U := (stB D b cst F q μ m d J hor g i).1
  set V := VB D b cst F q μ m d J hor g i
  let f : (U.add V).ι → ℝ := fun a => if hul (d := d) (J := J) ((U.add V).sup a) = T then ((U.add V).val a ω M Y).re else 0
  have oldfin : ∑' a : U.ι, (if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun z _ => old_sum hc hR p0 z) (all_sum (P := pmB d (Pm' D F q μ m) hor J) (fun a => U.sup a) _)
  have d1 := FH.W.summable_of_dom (f := fun a : U.ι => if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0)
    (N := fun a => if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) (fun a => by
      dsimp only
      by_cases h : hul (d := d) (J := J) (U.sup a) = T
      · rw [if_pos h, if_pos (hul_ne (h ▸ hT))]; exact FH.W.re_le_supN (P := pmB d (Pm' D F q μ m) hor J) hy ω M
      · rw [if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]; exact zero_le _) oldfin
  have d2 := FH.W.summable_of_dom (f := fun a : V.ι => if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0)
    (N := fun a => if hul (d := d) (J := J) (V.sup a) = T then NB D b cst F q μ m d J hor g i a else 0) (fun a => by
      dsimp only
      by_cases h : hul (d := d) (J := J) (V.sup a) = T
      · rw [if_pos h, if_pos h]; exact FH.W.re_le_supN (P := pmB d (Pm' D F q μ m) hor J) hy ω M
      · rw [if_neg h, if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]) (AB_fin p1 hT)
  have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : V.ι, f (Sum.inr a) := Summable.tsum_sum (f := f) d1.1 d2.1
  show |∑' a, f a - _| ≤ _
  rw [split]
  have e : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
  show |∑' a : U.ι, (if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0) + ∑' a : V.ι, (if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0) - _| ≤ _
  rw [e]
  exact d2.2
/-- **the sum over the supports through a cell** -/
theorem fib_sum (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) (hK : 0 ≤ KK) {n : ℕ} (hd : d ≤ n) (hJ : J ≤ n) (z : Cell)
    (S : Finset (Finset Cell)) (hS : ∀ X ∈ S, z ∈ X) : open Classical in
    ∑ X ∈ S, (1 + (FH.cdiam X : ℝ)) ^ 6 * (if fits d J X then (AB D b cst F q μ m d J hor g i (img d J X)).toReal else 0) ≤ 4 * (1 + (n : ℝ)) ^ 12 * KK := by
  classical
  set V := VB D b cst F q μ m d J hor g i
  set N := NB D b cst F q μ m d J hor g i
  have inn : ∀ {X}, fits d J X → (img d J X).Nonempty := fun h => (h.1.image _).image _
  have key : ∑ X ∈ S, er ((1 + (FH.cdiam X : ℝ)) ^ 6) * (if fits d J X then AB D b cst F q μ m d J hor g i (img d J X) else 0) ≤ er ((1 + (n:ℝ)) ^ 6) * (((d * d * J : ℕ) : ℝ≥0∞) * (((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er KK)) := by
    calc _ ≤ ∑ X ∈ S, er ((1 + (n:ℝ)) ^ 6) * ∑' a, (if fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X then N a else 0) := by
          refine Finset.sum_le_sum fun X hX => ?_
          by_cases h : fits d J X
          · simp only [h, true_and]
            refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 6)) _
            have := diam_fits h
            have m1 : ((max d J : ℕ) : ℝ) ≤ n := by exact_mod_cast max_le hd hJ
            linarith
          · simp only [if_neg h, mul_zero]; exact zero_le _
      _ = er ((1 + (n:ℝ)) ^ 6) * ∑' a, ∑ X ∈ S, (if fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X then N a else 0) := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      _ ≤ er ((1 + (n:ℝ)) ^ 6) * ∑' a, ((d * d * J : ℕ) : ℝ≥0∞) * (if (V.sup a).Nonempty then N a else 0) := by
          refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun a => ?_) _
          rw [← Finset.sum_filter]
          by_cases ne : (V.sup a).Nonempty
          · rw [Finset.sum_const, nsmul_eq_mul, if_pos ne]
            exact mul_le_mul_right' (by exact_mod_cast fib_card S z hS _) _
          · rw [Finset.filter_eq_empty_iff.2 fun X hX (h : fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X) => ne (hul_ne (h.2 ▸ inn h.1)), Finset.sum_empty]; exact zero_le _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' (mul_le_mul_left' (all_le p1) _) _
  have fin : ∀ X, (if fits d J X then AB D b cst F q μ m d J hor g i (img d J X) else 0) ≠ ⊤ := fun X => by
    split_ifs with h
    · exact AB_fin p1 (inn h)
    · exact ENNReal.zero_ne_top
  have re := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))) key
  rw [ENNReal.toReal_sum (fun X _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin X)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hK, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at re
  refine (le_of_eq (Finset.sum_congr rfl fun X _ => ?_)).trans (re.trans ?_)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; congr 1; split_ifs <;> simp
  · have v : ((d * d * J : ℕ) : ℝ) ≤ (1 + (n:ℝ)) ^ 3 := by
      push_cast
      have h1 : (d:ℝ) ≤ 1 + n := by have : (d:ℝ) ≤ n := by exact_mod_cast hd
                                    linarith
      have h2 : (J:ℝ) ≤ 1 + n := by have : (J:ℝ) ≤ n := by exact_mod_cast hJ
                                    linarith
      calc (d:ℝ) * d * J ≤ (1 + n) * (1 + n) * (1 + n) := by gcongr
        _ = _ := by ring
    calc (1 + (n:ℝ)) ^ 6 * (((d * d * J : ℕ) : ℝ) * (((4 * (d * d * J) : ℕ) : ℝ) * KK)) = 4 * (1 + (n:ℝ)) ^ 6 * (((d * d * J : ℕ) : ℝ) * ((d * d * J : ℕ) : ℝ)) * KK := by push_cast; ring
      _ ≤ 4 * (1 + (n:ℝ)) ^ 6 * ((1 + (n:ℝ)) ^ 3 * (1 + (n:ℝ)) ^ 3) * KK := by gcongr
      _ = _ := by ring
end diff
section main
variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2 C10T2)
/-- NAMED: the constants of C.4; `C_v ≥ 108` (the bound for balls about cells is proved with 108) -/
def CstB5 (Cf : ℝ → ℝ) (D : Local) (cst : CstF) (t : Fix3 → Thr) : Prop := ∃ Cv : ℝ, 108 ≤ Cv ∧ ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ C4, Cf Cv ≤ C4 ∧ ∀ q : Par, q.Ok F (t F) → CsOk (cq cst F q) Cv C4 F q
/-- NAMED: the clauses of C.1, C.2 for `pmB` (`Mod2`, `RestB`) and Input C.0 for `F_0`, for one σ-algebra on the mark lists -/
def InpB5 (D : Local) (b : SBas D) (cst : CstF) (C₅ Cr : Fix3 → ℝ) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    let P := Pm' D F q μ m; let c := cq cst F q
    ∃ mG : MeasurableSpace (ML (pmB d P hor J)), Mod2 (pmB d P hor J) KiB KtB g agB c (C₅ F) q.R₀ ∧ RestB P hor g mG ∧ In5 mG agB c (c.lam q.R₀ 0) (Cr F) (F0B b q.ε P hor d J c.κ g)
/-- the source rule: `SrcW` of FH.PB_All holds, because the graphs of the base files are the graphs of the text now -/
theorem lc2_of {rk M F q μ m j g Ccl ccl Clow} (h : FHGR.U.LC rk M F q μ m j g Ccl ccl Clow) : LC2 rk M F q μ m j g Ccl ccl Clow := fun Q lam ext a b c d e f =>
  ⟨fun G Fl hG => (h Q lam ext a b c d e f).1 G Fl hG.ok, (h Q lam ext a b c d e f).2⟩
theorem c10T_of2 {rk : FHG.RankRule} {M : FHG.Model} (h : C10T2 rk M) : FHGR.U.W.C10T rk M := fun Cl hCl F hF hτ => by
  obtain ⟨a, cs, hc, t, h⟩ := h Cl hCl F hF hτ
  exact ⟨a, cs, hc, t, fun q hq μ m S i g y h1 h2 h3 h4 h5 h6 h7 => h q hq μ m S i g y h1 h2 h3 h4 h5 h6 fun k hk => lc2_of (h7 k hk)⟩
omit [FHGR.U.Item3] in
/-- **Proposition C.10 for the definite prefix**; no hypothesis C.10 -/
theorem c10_B5 : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {C₅ Cr : Fix3 → ℝ} {t1 t2 t3 t4 : Fix3 → Thr},
    CstB5 Cf D cst t1 → InpB5 D b cst C₅ Cr t2 → CanB D b cst t3 → LCbr D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (prefB D b cst)) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := pre5 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨Cf, fun {_ D b cst rk C₅ Cr t1 t2 t3 t4} h1 h2 h3 h4 => c10T_of2 ?_⟩
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  set C₄₀ := Cf Cv
  intro Clow hCl F hF hτ
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ C₄₀ ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) (C₅ F) (Cr F) h.1 h.2.1 h.2.2).choose else 0
  refine ⟨4 * 211 ^ 12 * F.rh ^ 12 * C4, fun a b' r e => if 0 < (cst F a b' r e).cs then (cst F a b' r e).cs else 1, fun a b r e => by dsimp only; split_ifs with h <;> [exact h; exact one_pos],
    (((t1 F).sup (t2 F)).sup ((t3 F).sup (t4 F))).sup ⟨0, fun a b r e => R (cst F a b r e), 1, one_pos⟩, fun q hq μ m S i g y hS hi hs g0 g1 hy hl => ?_⟩
  obtain ⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩ := h1 q hq.left.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, hCl.le, c1.pos.2.2⟩⟩, c2, by show C₄₀ ≤ c.C4; rw [c3]; exact h4'⟩
  have hR : R c ≤ q.R₀ := hq.right.R.2
  have hR' : R c = (H (lw c) (C₅ F) (Cr F) hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) (C₅ F) (Cr F) hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  -- the torus
  set n := sid (FHG.Rj F q (i + 1)) with hn
  obtain ⟨n1, n2⟩ := sid_ge (FHG.Rj F q (i + 1))
  have mo : ∀ k ≤ i + 1, 200 * FHG.Rj F q k ≤ n := fun k hk => by
    have := Rj_mono hF (by linarith : 0 < q.R₀) (i + 1) hk; linarith
  obtain ⟨mG, md, rs5, inp⟩ := h2 F hF hτ q hq.left.left.right μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 (mo i (by omega)) (mo i (by omega))
  have lcp := h4 Clow hCl F hF hτ q hq.left.right.right μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 (mo i (by omega)) (mo i (by omega)) hl
  have rep : ∀ k ≤ i + 1, ∀ y' : FHG.Fld, y'.hor = y.hor → ‖FH.W.cx y'‖ ≤ (cq cst F q).del q.R₀ k → ∀ X h mk, prefB D b cst F q μ m k y' g X h mk = prefTB D b cst F q μ m n n k y' g X h mk :=
    fun k hk y' hy' hn' X h mk => by rw [h3 F hF hτ q hq.left.right.left μ m k y' g g0 g1 hn' n n n2 n2 (mo k hk) (mo k hk)]
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have rh1 : 1 ≤ F.rh := by rw [← e1]; linarith [c1.r.1]
  have rs : FHG.Rj F q (i + 1) = F.rh * FHG.Rj F q i := by unfold FHG.Rj; rw [pow_succ]; ring
  have ne0 : ∀ a, ((F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g).lab a).S.Nonempty := fun a => (inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmB n (Pm' D F q μ m) y.hor n).per := by
    show 200 * c.Rj q.R₀ i ≤ min (n : ℝ) (n : ℝ)
    rw [eR, min_self]; refine le_trans ?_ n1; rw [rs]
    nlinarith
  set F₀ := F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g
  have M5 : Mod5 (pmB n (Pm' D F q μ m) y.hor n) mG KiB KtB g agB c (C₅ F) q.R₀ := Mod5B (by rw [c2]; exact hv8) md rs5
  have pre := H q.R₀ hR _ mG KiB KtB g agB F₀ (Spn F₀) i ⟨⟨md.rate, md.cut, md.crude, md.geo, md.bgeo, md.balg, md.bana⟩, M5.gx, M5.lx, M5.mx⟩ (spn_ok _ ne0)
    ⟨inp.ok, inp.flag, inp.size, inp.B⟩ (spn_lok _) per (fun k hk => by rw [stage_low]; exact lcp k hk)
  have pr : ∀ k ≤ i + 1, Pre5 mG (Spn F₀) agB c q.R₀ k (stB D b cst F q μ m n n y.hor g k).1 (stB D b cst F q μ m n n y.hor g k).2 := fun k hk => by
    have := pre k hk; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B, this.okm⟩
  have hy' : ‖FH.W.cx y‖ ≤ c.del q.R₀ (i + 1) := by
    refine (FHGR.U.R3.cx_le y).trans (hy.trans (le_of_eq ?_))
    show (if 0 < c.cs then c.cs else 1) / _ = c.cs / _
    rw [if_pos c1.s.1, eR]
  have C41 : 1 ≤ c.C4 := c1.pos.2.2.2.2
  have K0 : 0 ≤ c.C4 * c.Rj q.R₀ i ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i)) := by rw [eR]; positivity
  refine ⟨fun X => if fits n n X then (AB D b cst F q μ m n n y.hor g i (img n n X)).toReal else 0, fun X h mk => ?_, fun z T hT => ?_⟩
  · rw [FH.P.modelP_pref hs, FH.P.modelP_pref hs, rep (i + 1) le_rfl y rfl hy' X h mk, rep i (Nat.le_succ i) y rfl (hy'.trans (FH.BR.del_anti c1 R1 i)) X h mk]
    unfold prefTB
    by_cases h0 : g = 0 ∧ pinIn X h
    · rw [if_pos h0, if_pos h0, sub_self, abs_zero]; dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0, if_neg h0]
    by_cases hf : fits n n X
    · dsimp only; rw [if_pos hf, if_pos hf, if_pos hf]
      exact valB_diff c1 R1 (pr i (Nat.le_succ i)) (pr (i + 1) le_rfl) hy' ((hf.1.image _).image _) _ _
    · dsimp only; rw [if_neg hf, if_neg hf, if_neg hf, sub_self, abs_zero]
  · refine (fib_sum (pr (i + 1) le_rfl) K0 (n := n) le_rfl le_rfl z T hT).trans ?_
    -- arithmetic
    set r := FHG.Rj F q i
    have r0 : 0 < r := by linarith
    have nb : 1 + (n:ℝ) ≤ 211 * F.rh * r := by
      have c0 : ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) < 100 * FHG.Rj F q (i + 1) + 1 := Nat.ceil_lt_add_one (by rw [rs]; positivity)
      have e : (n:ℝ) = 2 * ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) + 8 := by rw [hn]; unfold sid; push_cast; ring
      have : 1 ≤ F.rh * r := one_le_mul_of_one_le_of_one_le rh1 ri
      rw [e]; rw [rs] at c0 ⊢; linarith
    have ex : Real.exp (-(c.lam q.R₀ i * 2 ^ i)) ≤ Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹ := by
      have l := lam_two c1 R1 i
      rw [eR, e2] at l
      have lg : 6 * Real.log r ≤ 200 * Real.log (2 * r) := by
        have h1 := Real.log_nonneg ri
        have h2 : Real.log r ≤ Real.log (2 * r) := Real.log_le_log r0 (by linarith)
        linarith
      have : (r ^ 6)⁻¹ = Real.exp (-(6 * Real.log r)) := by rw [Real.exp_neg, show (6:ℝ) * Real.log r = ((6:ℕ):ℝ) * Real.log r by norm_num, Real.exp_nat_mul, Real.exp_log r0]
      rw [this, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e15 : r ^ (15 : ℝ) = r ^ 15 := by exact_mod_cast Real.rpow_natCast r 15
    rw [← hcdef, eR, e15, c3]
    have C40 : 0 ≤ C4 := by rw [← c3]; linarith
    calc 4 * (1 + (n:ℝ)) ^ 12 * (C4 * r ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i))) ≤ 4 * (211 * F.rh * r) ^ 12 * (C4 * r ^ 9 * (Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹)) := by gcongr
      _ = _ := by field_simp
end main
#print axioms c10_B5
end FH.R5
