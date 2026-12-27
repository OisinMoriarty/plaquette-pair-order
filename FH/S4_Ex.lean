/-
FH.S4_Ex (checker S4): **`FillOk` and `Grid17Ok` for one cube with 64 children** (8 interior, 56 with raw faces), anchors `∓q/𝖡² ≠ 0` on all temporal walls, two bad raw tiles, two half-actions and two added
actions on one raw lateral tile. Constants `exP`, `exC`. No axioms, no `sorry`.
-/
import FH.S4_Fill
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S4
open FH FH.DR FH.X FH.R4 FH.Fin
variable {i n e κ : ℕ} {q g : ℤ} {P : Params} {h : ℝ}
/-- size of the anchors -/
def Aq (i : ℕ) (q : ℤ) : ℝ := |(q : ℝ)| / (gB i : ℝ) ^ 2
theorem Aq0 : 0 ≤ Aq i q := by unfold Aq; positivity
theorem an_le (f : Face) : |an i q f| ≤ Aq i q := by
  have p : |((gB i : ℝ) ^ 2)| = (gB i : ℝ) ^ 2 := abs_of_nonneg (by positivity)
  cases f <;> simp only [an, abs_zero, abs_neg, abs_div, p] <;> first | exact Aq0 | exact le_rfl
/-- bound for the visited sum: `24·v²·s³` plus a surface term -/
def Rq (i n : ℕ) (q : ℤ) : ℝ := 24 * Aq i q ^ 2 * (hh i n : ℝ) ^ 3 + 192 * 4 ^ (n + 1) / gB i
theorem rawSum2 (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) : rawSum P h (cel i n k) (rc2 i n e κ q g ts k) (II e k) ≤ Rq i n q := by
  classical
  have g0 : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  set G : ℕ → ℝ := fun j => 2 * Aq i q ^ 2 * ((hh i n : ℝ) / 2 ^ j) ^ 3 + 32 / gB i with hG
  have G0 : ∀ j, 0 ≤ G j := fun j => by have := Aq0 (i := i) (q := q); positivity
  have t1 : ∀ T ∈ allTiles (gB i) (cel i n k), ¬ Bad P h (cel i n k) (rc2 i n e κ q g ts k) T → flux P (cel i n k) (rc2 i n e κ q g ts k) T ^ 2 / T.width (cel i n k) ≤ G T.j := fun T hT hb => by
    have nb : ¬ IsB n k T := fun hh => hb (by obtain ⟨rfl, rfl | rfl⟩ := hh <;> [exact bad2 hz ts (by norm_num); exact bad2 hz ts le_rfl])
    have a := flux2 hz ts hk hT nb
    have w := width_cel k hT
    have w0 : 0 < T.width (cel i n k) := g0.trans_le w
    have b := abs_sub_abs_le_abs_sub (flux P (cel i n k) (rc2 i n e κ q g ts k) T) (an i q T.f * T.width (cel i n k) ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (T.width (cel i n k)))] at b
    have c := mul_le_mul_of_nonneg_right (an_le (i := i) (q := q) T.f) (sq_nonneg (T.width (cel i n k)))
    have d : |flux P (cel i n k) (rc2 i n e κ q g ts k) T| ≤ Aq i q * T.width (cel i n k) ^ 2 + 4 := by linarith
    have d2 := pow_le_pow_left₀ (abs_nonneg _) d 2
    rw [sq_abs] at d2
    have e1 : flux P (cel i n k) (rc2 i n e κ q g ts k) T ^ 2 ≤ 2 * (Aq i q * T.width (cel i n k) ^ 2) ^ 2 + 32 := by nlinarith [sq_nonneg (Aq i q * T.width (cel i n k) ^ 2 - 4)]
    have e2 : T.width (cel i n k) = (hh i n : ℝ) / 2 ^ T.j := rfl
    calc _ ≤ (2 * (Aq i q * T.width (cel i n k) ^ 2) ^ 2 + 32) / T.width (cel i n k) := by gcongr
      _ = 2 * Aq i q ^ 2 * T.width (cel i n k) ^ 3 + 32 / T.width (cel i n k) := by field_simp
      _ ≤ _ := by rw [hG]; dsimp only; rw [← e2]; gcongr
  have t2 : ∑ T ∈ allTiles (gB i) (cel i n k), G T.j ≤ Rq i n q := by
    have dj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) tilesAt := fun a _ b _ hab => Finset.disjoint_left.2 fun T h1 h2 => hab ((mem_tilesAt_D.1 h1).1.symm.trans (mem_tilesAt_D.1 h2).1)
    unfold allTiles; rw [ll_c, Finset.sum_biUnion dj]
    have s1 : ∀ j ∈ Finset.range (n + 1), ∑ T ∈ tilesAt j, G T.j ≤ 12 * Aq i q ^ 2 * (hh i n : ℝ) ^ 3 * (1 / 2) ^ j + 192 / gB i * 4 ^ j := fun j _ => by
      rw [Finset.sum_congr rfl fun T hT => by rw [(mem_tilesAt_D.1 hT).1], Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_tilesAt j) (G0 j)).trans (le_of_eq ?_)
      rw [hG]; dsimp only
      have : (2 : ℝ) ^ j ≠ 0 := by positivity
      rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num, one_div, inv_pow]; field_simp; ring
    refine (Finset.sum_le_sum s1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have u1 : ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]; have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    have u2 : ∑ j ∈ Finset.range (n + 1), (4 : ℝ) ^ j ≤ 4 ^ (n + 1) := by
      rw [geom_sum_eq (by norm_num)]; have : (0 : ℝ) ≤ 4 ^ (n + 1) := by positivity
      linarith
    have := Aq0 (i := i) (q := q)
    have v1 := mul_le_mul_of_nonneg_left u1 (show 0 ≤ 12 * Aq i q ^ 2 * (hh i n : ℝ) ^ 3 by positivity)
    have v2 := mul_le_mul_of_nonneg_left u2 (show 0 ≤ 192 / (gB i : ℝ) by positivity)
    unfold Rq; rw [mul_div_right_comm]; linarith
  unfold rawSum; rw [hz.hy.B]
  refine (Finset.sum_le_sum fun T hT => t1 T (Finset.mem_filter.1 hT).1 (Finset.mem_filter.1 hT).2.2).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ => G0 _).trans t2
theorem badVol2 (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) : badVol P h (cel i n k) (rc2 i n e κ q g ts k) (II e k) ≤ 2 * (gB i : ℝ) ^ 3 := by
  classical
  unfold badVol; rw [hz.hy.B]
  have w : ∀ m, (tb n m).width (cel i n k) = gB i := fun m => by rw [wid k (show (tb n m).j ≤ n from le_rfl)]; simp [tb]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {tb n 0, tb n 1}) (fun T hT => ?_) fun T _ _ => ?_).trans ?_
  · obtain ⟨a, -, b⟩ := Finset.mem_filter.1 hT
    by_contra hc; refine good2 hz ts hk a (fun hh => hc ?_) b; simpa using hh.2
  · have : 0 ≤ T.width (cel i n k) := by unfold Tile.width cel; positivity
    positivity
  · rw [Finset.sum_pair (by simp [tb]), w, w]; linarith

def fil2 (i n e κ : ℕ) (q g : ℤ) : FH.Fill where
  m := 2 ^ e
  Sl := SL e
  nU := Fintype.card (US e)
  U j := cel i n (cU e j)
  rU j ts := rc2 i n e κ q g ts (cU e j)
  uU _ := an i q
  nV := 0
  V := Fin.elim0
  rV j := j.elim0
  nW := Fintype.card (WS e)
  W j := cel i n (cW e j)
  rW j ts := rc2 i n e κ q g ts (cW e j)
  I j := II e (cW e j)
  uW _ := an i q
  Rt _ := QQ i n e
  rt _ := rr2 i n e κ q g
  Rs _ := Rq i n q
set_option maxHeartbeats 2000000 in
theorem fil2_ok (hz : Hz i n e κ q g P h) {c : DConst} (h1 : 0 ≤ c.k₀) (h2 : 0 ≤ c.cP) (Cm : ℝ) {mult T : ℝ} (hm : 1 ≤ mult) (hT : 0 ≤ T)
    (hTb : 2 * (gB i : ℝ) ^ 3 ≤ (QQ i n e).s ^ (-(9 * P.σ)) * T) (hζ : (gB i : ℝ) ≤ (QQ i n e).s ^ P.ζ) :
    X.FillOk pal2 P c Cm 1 h mult (8 ^ e) (QQ i n e).s ((QQ i n e).s / 2 ^ e) (Aq i q) T (QQ i n e).vol (8 ^ e * Rq i n q) (fil2 i n e κ q g) where
  ne := SL_ne
  card := by show _ + 0 + _ ≤ _; rw [add_zero]; exact cards.le
  vol := by
    show ∑ j, (cel i n (cU e j)).vol + ∑ j : Fin 0, _ + ∑ j, (cel i n (cW e j)).vol = _
    refine Eq.trans ?_ vol_all
    congr 1; exact (add_eq_left).2 (Finset.sum_of_isEmpty (ι := Fin 0) _)
  reg j := ⟨near_cel _ h1 h2, side_cel _, an_le, fun ts hts => regular2 hz hts (cU_ok j) (cU_I j)⟩
  inh j := j.elim0
  raw j := by
    have E : 0 ≤ (QQ i n e).s ^ (-(9 * P.σ)) * T := by have := QQ1 (i := i) (n := n) (e := e); positivity
    refine ⟨near_cel _ h1 h2, side_cel _, fun f _ => an_le f, cW_I j, rfl, rootT2 hz hm hT E, condQ2 hz, fun ts hts =>
      ⟨?_, fun a ha => (sepC2 hz hts (cW_ok j)).clock a ha, sepC2 hz hts (cW_ok j), rawBox2 hz hts (cW_ok j), fun T' hT' _ hb => ?_, rawSum2 hz ts (cW_ok j), (badVol2 hz ts (cW_ok j)).trans hTb⟩⟩
    · rw [hz.hy.B]; exact (rawEmb2 (cW_ok j)).rawFrom
    · rw [hz.hy.B] at hT'
      have : IsB n (cW e j) T' := by by_contra hc; exact good2 hz ts (cW_ok j) hT' hc hb
      change T'.width (cel i n (cW e j)) ≤ _
      refine le_trans (le_of_eq ?_) hζ
      rcases this.2 with rfl | rfl
      · exact (wid (T := tb n 0) _ le_rfl).trans (by simp [tb])
      · exact (wid (T := tb n 1) _ le_rfl).trans (by simp [tb])
  rsum := by
    show ∑ j : Fin (Fintype.card (WS e)), Rq i n q ≤ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (Fintype.card (WS e) : ℝ) ≤ 8 ^ e := by exact_mod_cast (by have := cards (e := e); omega : Fintype.card (WS e) ≤ 8 ^ e)
    exact mul_le_mul_of_nonneg_right this (by unfold Rq; have := Aq0 (i := i) (q := q); positivity)
def grd2 (i n e κ : ℕ) (q g : ℤ) (N : ℕ) : Grid17 N where
  m := 2 ^ e
  Sl := SL e
  nE := 0
  E := Fin.elim0
  rE j := j.elim0
  kE := Fin.elim0
  uE := Fin.elim0
  nU := Fintype.card (US e)
  U j := cel i n (cU e j)
  rU j ts := rc2 i n e κ q g ts (cU e j)
  uU _ := an i q
  JU _ := Aq i q
  nV := 0
  V := Fin.elim0
  rV j := j.elim0
  JV := Fin.elim0
  nW := Fintype.card (WS e)
  W j := cel i n (cW e j)
  rW j ts := rc2 i n e κ q g ts (cW e j)
  I j := II e (cW e j)
  uW _ := an i q
  HW _ := Aq i q
  emb j := R4.em e (cW e j)
theorem grd2_ok (hz : Hz i n e κ q g P h) {c : DConst} (h1 : 0 ≤ c.k₀) (h2 : 0 ≤ c.cP) (a ε' Cm : ℝ) {Hb : ℝ} (hb : Aq i q ≤ Hb * a) {N : ℕ} (v : Fin N → V3_D) :
    X.Grid17Ok pal2 P c (QQ i n e).s a ε' Hb Cm 1 e (8 ^ e) v (QQ i n e) (rr2 i n e κ q g) (grd2 i n e κ q g N) := by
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
    regular := fun j => ⟨cok _, an_le, hb, fun ts hts => regular2 hz hts (cU_ok j) (cU_I j)⟩
    inherited := fun j => j.elim0
    raw := fun j => ⟨cok _, fun f _ => an_le f, Aq0, hb, cW_I j, II_opp hz.hy.e1 _, fun ts hts =>
      ⟨wf2 hts (cW_ok j), (net2 hz ts (cW_ok j)).1, (net2 hz ts (cW_ok j)).2, fun f hf => regF2 hz hts (cW_ok j) hf, by rw [hz.hy.B]; exact rawEmb2 (cW_ok j),
        fun b hb => by
          change b ∈ (rc2 i n e κ q g ts (cW e j)).added at hb; rw [add2] at hb; rw [addr]; simpa using (mem_pn hb).2, sepC2 hz hts (cW_ok j)⟩⟩
    inj := fun j j' T T' hT hf hT' hf' he => by
      rw [hz.hy.B] at hT hT'
      obtain ⟨u, v⟩ := em_inj (tl hT).2 (tl hT').2 hf hf' he
      exact ⟨cW_inj u, v⟩ }
/-- 64 children: 8 interior, 56 on the boundary -/
theorem cards2 : Fintype.card (US 2) = 8 ∧ Fintype.card (WS 2) = 56 := by decide
theorem hz_ex (n : ℕ) (hn : 1 ≤ n) (hq : qAp (exP 1 0 one_pos) (LL 5 n 2) ≤ 1 / 48) (κ : ℕ) : Hz 5 n 2 κ 100000 300000 (exP 1 0 one_pos) (exP 1 0 one_pos).h₀ := by
  refine ⟨hy_ex n (by norm_num) hq κ, ?_, hn, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [exP, gB, abs_of_pos]
/-- **64 children, concrete constants** (`h₀ = 1/400`, `𝖡 = 8192`, anchors `100000/8192²`, bad tiles with excess `400000`, `-200000`; row `κ = 1`) -/
theorem sixtyfour : ∀ᶠ n in Filter.atTop, (fil2 5 n 2 1 100000 300000).nU = 8 ∧ (fil2 5 n 2 1 100000 300000).nW = 56 ∧
    X.FillOk pal2 (exP 1 0 one_pos) (exC 0) 0 1 (exP 1 0 one_pos).h₀ 1 64 (QQ 5 n 2).s ((QQ 5 n 2).s / 4) (Aq 5 100000) ((QQ 5 n 2).s ^ (2.1 : ℝ)) (QQ 5 n 2).vol (64 * Rq 5 n 100000) (fil2 5 n 2 1 100000 300000) ∧
    (∀ (N : ℕ) (v : Fin N → V3_D), X.Grid17Ok pal2 (exP 1 0 one_pos) (exC 0) (QQ 5 n 2).s 1 1 1 0 1 2 64 v (QQ 5 n 2) (rr2 5 n 2 1 100000 300000) (grd2 5 n 2 1 100000 300000 N)) ∧
    (∀ ts, Bad (exP 1 0 one_pos) (exP 1 0 one_pos).h₀ (cel 5 n ⟨0, 0, 0⟩) (rc2 5 n 2 1 100000 300000 ts ⟨0, 0, 0⟩) (tb n 0)) ∧ (rr2 5 n 2 1 100000 300000).added ≠ [] := by
  have t : Filter.Tendsto (fun n : ℕ => (QQ 5 n 2).s) Filter.atTop Filter.atTop := by
    refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id)
    have a := gB_pos 5
    have b : n < 2 ^ (n + 2) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n 2))
    show n ≤ gB 5 * 2 ^ (n + 2); nlinarith
  filter_upwards [hq_ex 2, Filter.eventually_ge_atTop 1, t.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < (exP 1 0 one_pos).ζ by norm_num [exP])).eventually_ge_atTop (gB 5 : ℝ)),
    t.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 2.091 by norm_num)).eventually_ge_atTop (2 * (gB 5 : ℝ) ^ 3))] with n hn n1 hζ hb
  have hz := hz_ex n n1 hn 1
  have s1 := QQ1 (i := 5) (n := n) (e := 2)
  refine ⟨cards2.1, cards2.2, ?_, fun N v => ?_, fun ts => bad2 hz ts (by norm_num), by rw [addr]; simp⟩
  · have := fil2_ok hz (c := exC 0) (by norm_num [exC]) (by norm_num [exC]) 0 (le_refl (1 : ℝ)) (T := (QQ 5 n 2).s ^ (2.1 : ℝ)) (by positivity) ?_ hζ
    · norm_num at this ⊢; exact this
    · rw [← Real.rpow_add (by linarith)]; refine hb.trans (le_of_eq ?_); norm_num [exP]
  · have := grd2_ok hz (c := exC 0) (by norm_num [exC]) (by norm_num [exC]) 1 1 0 (Hb := 1) (by norm_num [Aq, gB, abs_of_pos]) v
    norm_num at this ⊢; exact this
#print axioms sixtyfour
end FH.S4
