/-
FH.R4_Fill: **examples for `FillOk` and `Grid17Ok`** with cells that are proper dyadic children of the cube and have the outer faces of the cube as raw faces. The cube of side `L = 𝖡·2^{n+e}` is divided into
`8^e` cells of side `L/2^e`; for `e = 1` these are the 8 children, all with three raw faces. The root record is not empty: a particle enters on `x₁ = lo` and leaves on `x₁ = hi`.
No axioms, no `sorry`.
-/
import FH.R4_CubeB
import FH.X_D17
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R4
open FH FH.DR FH.X
variable (i n e κ : ℕ)
abbrev T3 := Fin (2 ^ e) × Fin (2 ^ e) × Fin (2 ^ e)
def ix {e : ℕ} (t : T3 e) : Ix := ⟨t.1, t.2.1, t.2.2⟩
theorem ix_ok {e : ℕ} (t : T3 e) : (ix t).Ok e := ⟨t.1.2, t.2.1.2, t.2.2.2⟩
theorem ix_inj {e : ℕ} {t t' : T3 e} (h : ix t = ix t') : t = t' := by
  obtain ⟨a, b, c⟩ := t; obtain ⟨a', b', c'⟩ := t'
  simp only [ix, Ix.mk.injEq] at h
  simp only [Prod.mk.injEq]; exact ⟨Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩
/-- interior cells and boundary cells -/
abbrev US := {t : T3 e // II e (ix t) = ∅}
abbrev WS := {t : T3 e // ¬ II e (ix t) = ∅}
def cU (j : Fin (Fintype.card (US e))) : Ix := ix ((Fintype.equivFin (US e)).symm j).1
def cW (j : Fin (Fintype.card (WS e))) : Ix := ix ((Fintype.equivFin (WS e)).symm j).1
variable {i n e κ}
theorem cU_ok (j) : (cU e j).Ok e := ix_ok _
theorem cW_ok (j) : (cW e j).Ok e := ix_ok _
theorem cU_I (j) : II e (cU e j) = ∅ := ((Fintype.equivFin (US e)).symm j).2
theorem cW_I (j) : (II e (cW e j)).Nonempty := Finset.nonempty_iff_ne_empty.2 ((Fintype.equivFin (WS e)).symm j).2
theorem cW_inj {j j'} (h : cW e j = cW e j') : j = j' := (Fintype.equivFin (WS e)).symm.injective (Subtype.ext (ix_inj h))
theorem cards : Fintype.card (US e) + Fintype.card (WS e) = 8 ^ e := by
  have := Fintype.card_subtype_compl (fun t : T3 e => II e (ix t) = ∅)
  have h2 := Fintype.card_subtype_le (fun t : T3 e => II e (ix t) = ∅)
  have h3 : Fintype.card (T3 e) = 8 ^ e := by simp only [Fintype.card_prod, Fintype.card_fin]; rw [← mul_pow, ← mul_pow]; norm_num
  unfold US WS; omega
/-- for `e = 1` all 8 children are boundary cells -/
theorem cards1 : Fintype.card (US 1) = 0 ∧ Fintype.card (WS 1) = 8 := by decide
theorem vol_cel (k : Ix) : (cel i n k).vol = (hh i n : ℝ) ^ 3 := by simp only [Box.vol, cel]; ring
theorem vol_all : ∑ j, (cel i n (cU e j)).vol + ∑ j, (cel i n (cW e j)).vol = (QQ i n e).vol := by
  simp only [vol_cel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← add_mul, ← Nat.cast_add, cards]
  simp only [Box.vol, Fin.exBox]; rw [LL_eq]; push_cast
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 e, pow_mul]; ring
theorem side_cel (k : Ix) : (cel i n k).s = (QQ i n e).s / 2 ^ e := by
  show ((hh i n : ℕ) : ℝ) = ((LL i n e : ℕ) : ℝ) / 2 ^ e
  rw [LL_eq]; push_cast; field_simp
theorem nearcube (k : Ix) {r : ℝ} (hr : 0 ≤ r) : (cel i n k).IsNearCube r := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [cel, b₀] using cel_dvd i n k.a
  · simpa [cel, b₀] using cel_dvd i n k.b
  · exact_mod_cast (by simpa using cel_dvd i n 1 : (256 : ℤ) ∣ hh i n)
  · exact_mod_cast (by simpa using cel_dvd i n 1 : (256 : ℤ) ∣ hh i n)
  all_goals · simp only [cel, sub_self, abs_zero]; exact hr
theorem near_cel (k : Ix) {c : DConst} (h1 : 0 ≤ c.k₀) (h2 : 0 ≤ c.cP) : Near c (cel i n k) := by
  have : (0 : ℝ) ≤ (cel i n k).s := by simp [cel]
  exact nearcube k (le_min h1 (by positivity))
/-- bound for the visited sum of one cell -/
def Rb (i n : ℕ) : ℝ := 4 * (6 * 4 ^ (n + 1)) / gB i
theorem rawSum_le {P : Params} {h : ℝ} (hy : Hy i n e κ P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) : rawSum P h (cel i n k) (rc i n e κ ts k) (II e k) ≤ Rb i n := by
  classical
  have g : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  have cd : ((allTiles (gB i) (cel i n k)).card : ℝ) ≤ 6 * 4 ^ (n + 1) := by
    have a : ((allTiles (gB i) (cel i n k)).card : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), (6 * 4 ^ j : ℝ) := by
      unfold allTiles; rw [ll_c]
      have q : (((Finset.range (n + 1)).biUnion tilesAt).card : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), ((tilesAt j).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := Finset.range (n + 1)) (t := tilesAt))
      refine q.trans ?_
      exact Finset.sum_le_sum fun j _ => card_tilesAt j
    refine a.trans ?_
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ 4 ^ (n + 1) := by positivity
    linarith
  unfold rawSum; rw [hy.B]
  refine (Finset.sum_le_card_nsmul _ _ (4 / (gB i : ℝ)) fun T hT => ?_).trans ?_
  · have hT := (Finset.mem_filter.1 hT).1
    have a := flux_le hy (ts := ts) (κ := κ) hk hT
    have b : flux P (cel i n k) (rc i n e κ ts k) T ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (flux P (cel i n k) (rc i n e κ ts k) T)]
    exact div_le_div₀ (by norm_num) b g (width_cel k hT)
  · rw [nsmul_eq_mul]
    have : (((allTiles (gB i) (cel i n k)).filter fun T => T.f ∈ II e k ∧ ¬ Bad P h (cel i n k) (rc i n e κ ts k) T).card : ℝ) ≤ 6 * 4 ^ (n + 1) :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) cd
    unfold Rb; rw [mul_div_assoc', div_le_div_iff_of_pos_right g]; nlinarith
theorem badVol_0 {P : Params} {h : ℝ} (hy : Hy i n e κ P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) : badVol P h (cel i n k) (rc i n e κ ts k) (II e k) = 0 := by
  classical
  unfold badVol; rw [hy.B]
  exact Finset.sum_eq_zero fun T hT => absurd (Finset.mem_filter.1 hT).2.2 (good hy hk (Finset.mem_filter.1 hT).1)

/-- **the filling** -/
def fil (i n e κ : ℕ) : FH.Fill where
  m := 2 ^ e
  Sl := SL e
  nU := Fintype.card (US e)
  U j := cel i n (cU e j)
  rU j ts := rc i n e κ ts (cU e j)
  uU _ := 0
  nV := 0
  V := Fin.elim0
  rV j := j.elim0
  nW := Fintype.card (WS e)
  W j := cel i n (cW e j)
  rW j ts := rc i n e κ ts (cW e j)
  I j := II e (cW e j)
  uW _ := 0
  Rt _ := QQ i n e
  rt _ := rr i n e κ
  Rs _ := Rb i n
set_option maxHeartbeats 2000000 in
/-- **`FillOk` has an example whose cells are proper dyadic children of the root**: the cube of side `L` filled by the `8^e` cells of side `L/2^e`, `C_sep = 1`, anchors 0 -/
theorem fil_ok {P : Params} {h : ℝ} (hy : Hy i n e κ P h) (hh0 : 0 ≤ P.h₀) {c : DConst} (h1 : 0 ≤ c.k₀) (h2 : 0 ≤ c.cP) (Cm : ℝ) {mult T : ℝ} (hm : 1 ≤ mult) (hT : 0 ≤ T) :
    X.FillOk pal2 P c Cm 1 h mult (8 ^ e) (QQ i n e).s ((QQ i n e).s / 2 ^ e) 0 T (QQ i n e).vol (8 ^ e * Rb i n) (fil i n e κ) where
  ne := SL_ne
  card := by show _ + 0 + _ ≤ _; rw [add_zero]; exact cards.le
  vol := by
    show ∑ j, (cel i n (cU e j)).vol + ∑ j : Fin 0, _ + ∑ j, (cel i n (cW e j)).vol = _
    refine Eq.trans ?_ vol_all
    congr 1; exact (add_eq_left).2 (Finset.sum_of_isEmpty (ι := Fin 0) _)
  reg j := ⟨near_cel _ h1 h2, side_cel _, fun _ => by show |(0 : ℝ)| ≤ 0; simp, fun ts hts => regular hy hts (cU_ok j) (cU_I j)⟩
  inh j := j.elim0
  raw j := by
    have E : 0 ≤ (QQ i n e).s ^ (-(9 * P.σ)) * T := by have := QQ1 (i := i) (n := n) (e := e); positivity
    refine ⟨near_cel _ h1 h2, side_cel _, fun _ _ => by show |(0 : ℝ)| ≤ 0; simp, cW_I j, rfl, rootT hy hm hT E, condQ hh0, fun ts hts =>
      ⟨?_, fun a ha => ?_, sepC hy hts (cW_ok j), rawBox hy hts (cW_ok j), fun T' hT' _ hb => ?_, rawSum_le hy ts (cW_ok j), ?_⟩⟩
    · rw [hy.B]; exact (rawEmb (cW_ok j)).rawFrom
    · change a ∈ (rc i n e κ ts (cW e j)).added at ha; rw [rc_added] at ha; simp at ha
    · rw [hy.B] at hT'; exact absurd hb (good hy (cW_ok j) hT')
    · exact (badVol_0 hy ts (cW_ok j)).le.trans E
  rsum := by
    show ∑ j : Fin (Fintype.card (WS e)), Rb i n ≤ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (Fintype.card (WS e) : ℝ) ≤ 8 ^ e := by exact_mod_cast (by have := cards (e := e); omega : Fintype.card (WS e) ≤ 8 ^ e)
    exact mul_le_mul_of_nonneg_right this (by unfold Rb; positivity)

/-- the grid of Theorem D.17 -/
def grd (i n e κ : ℕ) (N : ℕ) : Grid17 N where
  m := 2 ^ e
  Sl := SL e
  nE := 0
  E := Fin.elim0
  rE j := j.elim0
  kE := Fin.elim0
  uE := Fin.elim0
  nU := Fintype.card (US e)
  U j := cel i n (cU e j)
  rU j ts := rc i n e κ ts (cU e j)
  uU _ := 0
  JU _ := 0
  nV := 0
  V := Fin.elim0
  rV j := j.elim0
  JV := Fin.elim0
  nW := Fintype.card (WS e)
  W j := cel i n (cW e j)
  rW j ts := rc i n e κ ts (cW e j)
  I j := II e (cW e j)
  uW _ := 0
  HW _ := 0
  emb j := em e (cW e j)
/-- **`Grid17Ok` has an example** with `D = L`, `j = e`: no exposed cells, `8^e` cells of side `D/2^e`, the boundary cells with raw outer faces; `emb` is injective -/
theorem grd_ok {P : Params} {h : ℝ} (hy : Hy i n e κ P h) {c : DConst} (h1 : 0 ≤ c.k₀) (h2 : 0 ≤ c.cP) (a ε' Cm : ℝ) {Hb : ℝ} (hb : 0 ≤ Hb * a) {N : ℕ} (v : Fin N → V3_D) :
    X.Grid17Ok pal2 P c (QQ i n e).s a ε' Hb Cm 1 e (8 ^ e) v (QQ i n e) (rr i n e κ) (grd i n e κ N) := by
  have cok : ∀ k : Ix, CellOk c (QQ i n e).s e (cel i n k) := fun k => by
    refine ⟨nearcube k (by positivity), ?_, (side_cel k).le⟩
    rw [side_cel (e := e) k]
    have := QQ1 (i := i) (n := n) (e := e)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ e))
  exact {
    ne := SL_ne
    card := by show 0 + _ + 0 + _ ≤ _; rw [zero_add, add_zero]; exact cards.le
    vol := by
      show ∑ j : Fin 0, _ + ∑ j, (cel i n (cU e j)).vol + ∑ j : Fin 0, _ + ∑ j, (cel i n (cW e j)).vol = _
      rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, add_zero, zero_add]; exact vol_all
    exposed := fun j => j.elim0
    regular := fun j => ⟨cok _, fun _ => by show |(0 : ℝ)| ≤ 0; simp, hb, fun ts hts => FH.R4.regular hy hts (cU_ok j) (cU_I j)⟩
    inherited := fun j => j.elim0
    raw := fun j => ⟨cok _, fun _ _ => by show |(0 : ℝ)| ≤ 0; simp, le_rfl, hb, cW_I j, II_opp hy.e1 _, fun ts hts =>
      ⟨rc_wf hts (cW_ok j), (rc_net ts _).1, (rc_net ts _).2, fun f hf => regF hy hts (cW_ok j) hf, by rw [hy.B]; exact rawEmb (cW_ok j),
        fun b hb => by change b ∈ (rc i n e κ ts (cW e j)).added at hb; rw [rc_added] at hb; simp at hb, sepC hy hts (cW_ok j)⟩⟩
    inj := fun j j' T T' hT hf hT' hf' he => by
      rw [hy.B] at hT hT'
      obtain ⟨u, v⟩ := em_inj (tl hT).2 (tl hT').2 hf hf' he
      exact ⟨cW_inj u, v⟩ }

/-- the parameters `exP` (all of Lemma 0.2, (D1)) satisfy `Hy` for every large cube -/
theorem hy_ex (n : ℕ) {e : ℕ} (he : 1 ≤ e) (hq : qAp (exP 1 0 one_pos) (LL 5 n e) ≤ 1 / 48) (κ : ℕ) : Hy 5 n e κ (exP 1 0 one_pos) (exP 1 0 one_pos).h₀ := by
  refine ⟨by norm_num, he, rfl, rfl, by norm_num [exP], ?_, ?_, hq⟩ <;> norm_num [exP, gB]
theorem hq_ex (e : ℕ) : ∀ᶠ n in Filter.atTop, qAp (exP 1 0 one_pos) (LL 5 n e) ≤ 1 / 48 := by
  have t : Filter.Tendsto (fun n : ℕ => ((LL 5 n e : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id)
    have a := gB_pos 5
    have b : n < 2 ^ (n + e) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n e))
    show n ≤ gB 5 * 2 ^ (n + e); nlinarith
  have s : (0 : ℝ) < 4 * (exP 1 0 one_pos).σ := by norm_num [exP]
  have := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop s).comp t))
  exact (this.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))).mono fun n h => h
/-- **8 children, concrete constants**: for all large `n`, with the constants `exP`, `exC` (which satisfy `StateOk`) -/
theorem eight : ∀ᶠ n in Filter.atTop, (fil 5 n 1 0).nU = 0 ∧ (fil 5 n 1 0).nW = 8 ∧
    X.FillOk pal2 (exP 1 0 one_pos) (exC 0) 0 1 (exP 1 0 one_pos).h₀ 1 8 (QQ 5 n 1).s ((QQ 5 n 1).s / 2) 0 1 (QQ 5 n 1).vol (8 * Rb 5 n) (fil 5 n 1 0) ∧
    ∀ (N : ℕ) (v : Fin N → V3_D), X.Grid17Ok pal2 (exP 1 0 one_pos) (exC 0) (QQ 5 n 1).s 1 1 1 0 1 1 8 v (QQ 5 n 1) (rr 5 n 1 0) (grd 5 n 1 0 N) := by
  filter_upwards [hq_ex 1] with n hn
  have hy := hy_ex n le_rfl hn 0
  refine ⟨cards1.1, cards1.2, ?_, fun N v => ?_⟩
  · simpa using fil_ok hy (by norm_num [exP]) (c := exC 0) (by norm_num [exC]) (by norm_num [exC]) 0 (le_refl (1 : ℝ)) (zero_le_one' ℝ)
  · simpa using grd_ok hy (c := exC 0) (by norm_num [exC]) (by norm_num [exC]) 1 1 0 (Hb := 1) (by norm_num) v
#print axioms fil_ok
#print axioms grd_ok
#print axioms eight
end FH.R4
