/-
FH.R4_CubeB: the cells of FH.R4_Cube have small fluxes, good tiles, standard ports with anchor 0 on the inner faces, separated times; the root record passes the tests of `RootTests`.
No axioms, no `sorry`.
-/
import FH.R4_Cube
import FH.R3_Adm
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R4
open FH FH.DR FH.X

/-- what is used of the parameters: grain `gB i ≥ 512`, `ν = 1`, fixed tolerances not smaller than `2/𝖡²`, root side large -/
structure Hy (i n e κ : ℕ) (P : Params) (h : ℝ) : Prop where
  i1 : 1 ≤ i
  e1 : 1 ≤ e
  B : P.B = gB i
  ν : P.ν = 1
  σ : 0 ≤ P.σ
  h : 2 < h * (gB i : ℝ) ^ 2
  C : 2 ≤ P.C₀ * (gB i : ℝ) ^ 2
  q : qAp P (LL i n e) ≤ 1 / 48
variable {i n e κ : ℕ} {P : Params} {h : ℝ}

theorem word_ok (hi : 1 ≤ i) {T : Tile} (hT : T ∈ allTiles (gB i) (QQ i n e)) (hf : T.f.temporal = true) :
    NP (QQ i n e) (ww i n e) T = (T.sites (QQ i n e)).card ∧ Mobile (T.sites (QQ i n e)) (ww i n e) := by
  obtain ⟨h1, h2⟩ := mem_allTiles hT
  have h3 := (mem_tilesAt_D.1 h2).2
  have b1 : 512 ≤ gB i := by unfold gB; have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi; omega
  have b2 : gB i ≤ LL i n e := Nat.le_mul_of_pos_right _ (by positivity)
  have b3 : 256 ∣ LL i n e := ⟨2 ^ i * 2 ^ (n + e), by unfold LL gB; ring⟩
  have h1' : T.j ≤ lastLevel (gB i) (LL i n e) := h1
  have := wJ_all pal2 (LL_pos i n e) b3 b1 b2 (lastLevel (gB i) (LL i n e) - T.j) T.j T.f (T.k1, T.k2) hf (by omega) h3.1 h3.2
  refine ⟨?_, this.2⟩
  have h4 : (NP (QQ i n e) (ww i n e) T : ℝ) - (T.sites (QQ i n e)).card = 0 := by
    rw [← this.1]; simp [Fin.siteSum, NP, count, ww]
  exact_mod_cast sub_eq_zero.1 h4
theorem word_cel (hi : 1 ≤ i) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f.temporal = true) :
    NP (cel i n k) (ww i n e) T = (T.sites (cel i n k)).card ∧ Mobile (T.sites (cel i n k)) (ww i n e) := by
  obtain ⟨h1, h2, h3⟩ := tl hT
  have := word_ok hi (em_mem hk hT) (show (em e k T).f.temporal = true from hf)
  unfold NP at this ⊢
  rwa [em_sites hk h1 h2 h3 hf] at this
theorem width_cel (k : Ix) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : (gB i : ℝ) ≤ T.width (cel i n k) :=
  width_ge (gB_pos i) (by have : gB i ≤ hh i n := Nat.le_mul_of_pos_right _ (by positivity)
                          show ((gB i : ℕ) : ℝ) ≤ ((hh i n : ℕ) : ℝ)
                          exact_mod_cast this) hT
theorem width_Q {T : Tile} (hT : T ∈ allTiles (gB i) (QQ i n e)) : (gB i : ℝ) ≤ T.width (QQ i n e) :=
  width_ge (gB_pos i) (by have : gB i ≤ LL i n e := Nat.le_mul_of_pos_right _ (by positivity)
                          show ((gB i : ℕ) : ℝ) ≤ ((LL i n e : ℕ) : ℝ)
                          exact_mod_cast this) hT
theorem on_sub (Q : Box) (lam : Record) (T : Tile) : (onTile Q lam T).Sublist lam.acts := by unfold onTile; exact List.filter_sublist
/-- fluxes are at most 2 -/
theorem flux_le (hy : Hy i n e κ P h) {ts : Fin (2 ^ e) → ℝ} {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : |flux P (cel i n k) (rc i n e κ ts k) T| ≤ 2 := by
  have d := dn_le' (on_sub (cel i n k) (rc i n e κ ts k) T)
  have key : flux P (cel i n k) (rc i n e κ ts k) T = -(sumDn (onTile (cel i n k) (rc i n e κ ts k) T) : ℝ) := by
    unfold flux
    cases hf : T.f <;> dsimp only
    all_goals
      have := (word_cel hy.i1 hk hT (by rw [hf]; rfl)).1
      first
      | rw [show (rc i n e κ ts k).wlo = ww i n e from rfl, this, hy.ν]; push_cast; ring
      | rw [show (rc i n e κ ts k).whi = ww i n e from rfl, this, hy.ν]; push_cast; ring
  rw [key, abs_neg]; exact d
theorem big (hy : Hy i n e κ P h) {w : ℝ} (hw : (gB i : ℝ) ≤ w) : 2 < h * w ^ 2 := by
  have p : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  have h0 : 0 < h := by by_contra hc; push_neg at hc; nlinarith [hy.h, mul_nonneg (neg_nonneg.2 hc) (sq_nonneg (gB i : ℝ))]
  have := pow_le_pow_left₀ p.le hw 2
  nlinarith [hy.h]
/-- **every tile of a cell is good** -/
theorem good (hy : Hy i n e κ P h) {ts : Fin (2 ^ e) → ℝ} {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : ¬ Bad P h (cel i n k) (rc i n e κ ts k) T := by
  have b := big hy (width_cel k hT)
  unfold Bad
  by_cases hf : T.f.temporal = true
  · rw [if_pos hf]; dsimp only
    rw [show (if T.f = .tlo then (rc i n e κ ts k).wlo else (rc i n e κ ts k).whi) = ww i n e by split_ifs <;> rfl]
    obtain ⟨w1, w2⟩ := word_cel hy.i1 hk hT hf
    rintro (h' | h' | h')
    · rw [w1, hy.ν] at h'; push_cast at h'; rw [one_mul, sub_self, abs_zero] at h'; linarith
    · linarith [flux_le hy (ts := ts) (κ := κ) hk hT]
    · exact h' w2
  · rw [if_neg hf]; rintro ⟨θ, h' | h'⟩
    · linarith [dn_le' (List.filter_sublist.trans (on_sub (cel i n k) (rc i n e κ ts k) T) : (((onTile (cel i n k) (rc i n e κ ts k) T).filter fun a => decide (a.t < θ))).Sublist _)]
    · linarith [dn_le' (List.filter_sublist.trans (on_sub (cel i n k) (rc i n e κ ts k) T) : (((onTile (cel i n k) (rc i n e κ ts k) T).filter fun a => decide (θ ≤ a.t))).Sublist _)]
/-- a crossing on an inner face lies in the first elementary time interval of its cell, in a slot -/
theorem slot {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {l : ℕ} (h0 : l ≠ 0) (h1 : l < 2 ^ e) {k : Ix} (hc : k.c = 0) {m : ℕ} (ht : tm e ts l ∈ ivlt (cel i n k) n m) :
    ∃ s < pal2.N, tplane (cel i n k) n m + pal2.lo s ≤ tm e ts l ∧ tm e ts l ≤ tplane (cel i n k) n m + pal2.lo s + pal2.len := by
  obtain ⟨a, b⟩ := tm_mid hts h0 h1
  obtain ⟨-, r2⟩ := tm_rng hts l h1.le
  have e1 : tplane (cel i n k) n m = 1 / 2 + (gB i : ℝ) * m := by rw [cel_tp i n k n m le_rfl, hc]; simp
  have m0 : m = 0 := by
    by_contra hm
    have q : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    have g : (256 : ℝ) ≤ gB i := by exact_mod_cast gB_ge
    have := ht.1; rw [e1] at this; nlinarith
  rw [e1, m0]
  refine ⟨l % 2, Nat.mod_lt _ (by norm_num), ?_, ?_⟩ <;> simp only [pal2, mkPal] <;> push_cast <;> [refine le_trans (le_of_eq ?_) a; refine b.trans (le_of_eq ?_)] <;> ring
/-- **standard ports with anchor 0 on the inner faces** -/
theorem regF (hy : Hy i n e κ P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) {f : Face} (hf : f ∉ II e k) : RegFace pal2 P (cel i n k) (rc i n e κ ts k) f 0 where
  lat ht T hT hTf := by
    rw [hy.B, ll_c] at hT
    obtain ⟨j1, -, -⟩ := mem_tilesAt_D.1 hT
    by_cases a : T.f = .x1lo
    · have ka : k.a ≠ 0 := fun hc => hf (mem_II.2 (by rw [← hTf, a]; exact hc))
      unfold StdLateral
      rw [on_lo a]
      split_ifs with b
      · refine ⟨⟨1, false, false, by simp [aL, portLetters]⟩, fun x hx => ?_⟩
        rw [List.mem_singleton] at hx; subst hx
        have t := b.2; unfold Tile.region at t; rw [a] at t
        rw [j1] at t ⊢; exact slot hts ka hk.1 b.1.2 t.2
      · exact ⟨⟨0, false, false, by simp [portLetters]⟩, by simp⟩
    by_cases b : T.f = .x1hi
    · have ka : k.a + 1 ≠ 2 ^ e := fun hc => hf (mem_II.2 (by rw [← hTf, b]; exact hc))
      unfold StdLateral
      rw [on_hi b]
      split_ifs with c
      · refine ⟨⟨-1, false, false, by simp [aR', portLetters]⟩, fun x hx => ?_⟩
        rw [List.mem_singleton] at hx; subst hx
        have t := c.2; unfold Tile.region at t; rw [b] at t
        rw [j1] at t ⊢; exact slot hts (l := k.a + 1) (by omega) (by have := hk.1; omega) c.1.2 t.2
      · exact ⟨⟨0, false, false, by simp [portLetters]⟩, by simp⟩
    · unfold StdLateral; rw [on_ne a b]
      exact ⟨⟨0, false, false, by simp [portLetters]⟩, by simp⟩
  tem ht T hT hTf := by
    rw [hy.B, ll_c] at hT
    obtain ⟨j1, k1, k2⟩ := mem_tilesAt_D.1 hT
    have htf : T.f.temporal = true := by rw [hTf]; exact ht
    rw [show (if f = .tlo then (rc i n e κ ts k).wlo else (rc i n e κ ts k).whi) = ww i n e by split_ifs <;> rfl]
    have mem : T ∈ allTiles (gB i) (cel i n k) := Finset.mem_biUnion.2 ⟨n, by rw [ll_c]; exact Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
    have es := em_sites (i := i) hk j1.le (by rw [j1]; exact k1) (by rw [j1]; exact k2) htf
    obtain ⟨e1, e2, e3⟩ := mem_tilesAt_D.1 (em_elem hk hT)
    refine ⟨0, fun x hx => ?_⟩
    rw [(word_cel hy.i1 hk mem htf).1]
    rw [← es] at hx ⊢
    have L0 : lastLevel (gB i) (LL i n e) = (em e k T).j := by rw [e1]; exact ll_Q
    have := stw_on pal2 (LL_pos i n e) ⟨2 ^ i * 2 ^ (n + e), by unfold LL gB; ring⟩ (T := em e k T) htf (by rw [e1]; exact e2) (by rw [e1]; exact e3) hx
    unfold ww wJ; rw [L0]; exact this
  r1 T hT _ := by
    rw [hy.B] at hT; rw [zero_mul, sub_zero]; exact (flux_le hy hk hT).trans (by norm_num)
theorem II_opp (he : 1 ≤ e) (k : Ix) : ¬ (.x1lo ∈ II e k ∧ .x1hi ∈ II e k) ∧ ¬ (.x2lo ∈ II e k ∧ .x2hi ∈ II e k) ∧ ¬ (.tlo ∈ II e k ∧ .thi ∈ II e k) := by
  have h2 : 2 ≤ 2 ^ e := by calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  simp only [mem_II, onF]; omega
theorem rawBox (hy : Hy i n e κ P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) : RawBox pal2 P h (cel i n k) (rc i n e κ ts k) (II e k) 0 where
  wf := rc_wf hts hk
  std _ hf := regF hy hts hk hf
  net := (rc_net ts k).1
  par := (rc_net ts k).2
  opp := II_opp hy.e1 k
  root T hT _ := good hy hk (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT⟩)
theorem rc_half {ts : Fin (2 ^ e) → ℝ} {k : Ix} {a : Action} (h : a ∈ (rc i n e κ ts k).acts) : a.kind = .half := by rcases (mem_rc h).2 with rfl | rfl <;> rfl
theorem rc_added (ts : Fin (2 ^ e) → ℝ) (k : Ix) : (rc i n e κ ts k).added = [] := by
  unfold Record.added; rw [List.filter_eq_nil_iff]; intro a ha; rw [rc_half ha]; decide
/-- interior cells are regular -/
theorem regular (hy : Hy i n e κ P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) (hI : II e k = ∅) : Regular pal2 P (cel i n k) (rc i n e κ ts k) 0 where
  wf := rc_wf hts hk
  half _ ha := rc_half ha
  face f := regF hy hts hk (by rw [hI]; simp)
  site := by
    have := hh_ge (i := i) (n := n)
    unfold rc; dsimp only; split_ifs
    · refine List.pairwise_pair.2 fun hs => ?_
      simp only [aL, aR', Prod.mk.injEq] at hs; push_cast at hs; omega
    · exact List.Pairwise.nil
  net := (rc_net ts k).1
  par := (rc_net ts k).2
theorem rr_clock : (rr i n e κ).clock = [1 / 2 + 1 / 48, 1] := by
  have : 2 ^ e - 1 + 1 = 2 ^ e := Nat.sub_add_cancel Nat.one_le_two_pow
  simp [rr, Record.clock, aL, aR', tm0, this, tmE]
theorem rr_added : (rr i n e κ).added = [] := by simp [rr, Record.added, aL, aR']
theorem pl_far {g : ℕ} (hg : 256 ≤ g) {t : ℝ} (h1 : 1 / 2 + 1 / 48 ≤ t) (h2 : t ≤ 1) (m : ℕ) : 1 / 48 ≤ |t - (1 / 2 + (g : ℝ) * m)| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [le_abs]; left; push_cast; linarith
  · have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have b : (256 : ℝ) ≤ g := by exact_mod_cast hg
    rw [le_abs]; right; nlinarith
theorem LL_rpow : ((QQ i n e).s) ^ (-(1 : ℝ)) ≤ 1 / 48 := by
  have : 256 ≤ LL i n e := gB_ge.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have : (256 : ℝ) ≤ LL i n e := by exact_mod_cast this
  show ((LL i n e : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ _
  rw [Real.rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
/-- **the times are separated** -/
theorem sepC (hy : Hy i n e κ P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) : SepC pal2 P 1 (QQ i n e) (rr i n e κ) (cel i n k) (rc i n e κ ts k) (II e k) where
  std := by
    refine ⟨fun a ha hf => ?_, ?_⟩
    · obtain ⟨⟨kb, kc⟩, h⟩ := mem_rc ha
      have pl : ∀ l, l ≤ 2 ^ e → ∀ m ≤ 2 ^ lastLevel P.B (cel i n k).s, (QQ i n e).s ^ (-(1 : ℝ)) ≤ |tm e ts l - tplane (cel i n k) (lastLevel P.B (cel i n k).s) m| := fun l hl m _ => by
        refine LL_rpow.trans ?_
        obtain ⟨r1, r2⟩ := tm_rng hts l hl
        rw [hy.B, ll_c, cel_tp i n k n m le_rfl, kc]
        have := pl_far (g := gB i) gB_ge r1 r2 m
        simpa using this
      have rt : ∀ l, l ≠ 0 → l < 2 ^ e → ∀ r ∈ (rr i n e κ).clock, (QQ i n e).s ^ (-(1 : ℝ)) ≤ |tm e ts l - r| := fun l h0 h1 r hr => by
        refine LL_rpow.trans ?_
        obtain ⟨u, v⟩ := tm_root hts h0 h1
        rw [rr_clock] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption
      have hk1 := hk.1
      rcases h with rfl | rfl
      · exact ⟨rt k.a (fun hc => hf.1 (mem_II.2 hc)) hk.1, pl k.a hk.1.le⟩
      · have : k.a + 1 ≠ 2 ^ e := fun hc => hf.1 (mem_II.2 hc)
        exact ⟨rt (k.a + 1) (by omega) (by omega), pl (k.a + 1) (by omega)⟩
    · unfold rc; dsimp only; split_ifs
      · exact List.pairwise_pair.2 fun _ _ => LL_rpow.trans (tm_gap hts hy.e1 _ hk.1)
      · exact List.Pairwise.nil
  stdAdded _ _ _ b hb := by rw [rr_added] at hb; simp at hb
  stdHalf _ ha _ := rc_half ha
  planes m hm := by
    rw [hy.B, ll_c] at hm ⊢; rw [ll_Q]
    refine ⟨k.c * 2 ^ n + m, ?_, ?_⟩
    · rw [pow_add]; have := hk.2.2; nlinarith [Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt this), Nat.pow_pos (n := n) (show 0 < 2 by norm_num)]
    · rw [cel_tp i n k n m le_rfl, Q_tp i n e _ n m le_rfl]
  caps a ha hc := by rw [rc_half ha] at hc; cases hc
  pin a ha := by rw [rc_added] at ha; simp at ha
  near a ha := by rw [rc_added] at ha; simp at ha
  foot a ha := by rw [rc_added] at ha; simp at ha
  self := by rw [rc_added]; exact List.Pairwise.nil
  clock a ha := by rw [rc_added] at ha; simp at ha
  plane a ha := by rw [rc_added] at ha; simp at ha
  site := by
    have := hh_ge (i := i) (n := n)
    unfold SiteGap rc; dsimp only; split_ifs
    · refine List.pairwise_pair.2 fun _ _ hs => ?_
      simp only [aL, aR', Prod.mk.injEq] at hs; push_cast at hs; omega
    · exact List.Pairwise.nil
theorem KP_le (T : Tile) : KP (QQ i n e) (rr i n e κ) T ≤ 2 := by unfold KP; exact (on_sub _ _ _).length_le.trans (by simp [rr])
theorem QQ1 : (1 : ℝ) ≤ (QQ i n e).s := by
  show (1 : ℝ) ≤ ((LL i n e : ℕ) : ℝ)
  exact_mod_cast LL_pos i n e
/-- **the root record passes the tests** of Lemma D.8′ -/
theorem rootT (hy : Hy i n e κ P h) {mult T EL ζ : ℝ} (hm : 1 ≤ mult) (hT : 0 ≤ T) (hE : 0 ≤ EL) : RootTests P mult (mult * P.C₀) ζ EL T (QQ i n e) (rr i n e κ) := by
  have s1 := QQ1 (i := i) (n := n) (e := e)
  have g : (256 : ℝ) ≤ gB i := by exact_mod_cast gB_ge
  have q0 := hy.q
  have qp : 0 < qAp P (LL i n e) := Real.exp_pos _
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold test2; dsimp only; rw [hy.B, ll_Q]
    have a : ((∑ T ∈ tilesAt (n + e), KP (QQ i n e) (rr i n e κ) T : ℕ) : ℝ) ≤ 12 * 4 ^ (n + e) := by
      have : ∑ T ∈ tilesAt (n + e), KP (QQ i n e) (rr i n e κ) T ≤ (tilesAt (n + e)).card * 2 := by
        refine (Finset.sum_le_card_nsmul _ _ 2 fun T _ => KP_le T).trans (by simp)
      have b := card_tilesAt (n + e)
      calc _ ≤ (((tilesAt (n + e)).card * 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ _ := by push_cast; linarith
    have b : (12 : ℝ) * 4 ^ (n + e) ≤ (QQ i n e).s ^ (2 : ℝ) := by
      rw [Real.rpow_two]; show _ ≤ ((LL i n e : ℕ) : ℝ) ^ 2
      have e4 : (4 : ℝ) ^ (n + e) = (2 ^ (n + e)) ^ 2 := by rw [← pow_mul, mul_comm (n + e) 2, pow_mul]; norm_num
      unfold LL; push_cast; rw [mul_pow, e4]
      have g2 : (12 : ℝ) ≤ (gB i : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right g2 (sq_nonneg _)
    have c : (QQ i n e).s ^ (2 : ℝ) ≤ (QQ i n e).s ^ (2 + 3 * P.σ) := Real.rpow_le_rpow_of_exponent_le s1 (by linarith [hy.σ])
    have d : 0 ≤ (QQ i n e).s ^ (2 + 3 * P.σ) := by positivity
    exact (a.trans b).trans (c.trans (le_mul_of_one_le_left d hm))
  · refine ⟨by rw [rr_clock]; norm_num, capOrd_of_nocap (by simp [rr, aL, aR'])⟩
  · rw [rr_clock]; intro t ht k _
    rw [hy.B, ll_Q]
    refine q0.trans ?_
    have := Q_tp i n e 0 n k le_rfl
    simp only [zero_mul, zero_add, Nat.cast_zero, Nat.sub_self, pow_zero, mul_one] at this
    rw [this]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact pl_far gB_ge (by norm_num) (by norm_num) k
  · rw [rr_clock, FH.R3.gaps_two (by norm_num)]
    have : logp (qAp P (QQ i n e).s / (1 - (1 / 2 + 1 / 48))) = 0 := by
      unfold logp; rw [max_eq_left]
      refine Real.log_nonpos (div_nonneg qp.le (by norm_num)) ?_
      rw [div_le_one (by norm_num)]; exact q0.trans (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, add_zero]
    have : 0 ≤ (QQ i n e).s := by linarith
    have m0 : 0 ≤ mult := by linarith
    positivity
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)) hE
    have hw := width_Q (hy.B ▸ (Finset.mem_filter.1 hT).1)
    have a : (KP (QQ i n e) (rr i n e κ) T : ℝ) ≤ 2 := by exact_mod_cast KP_le T
    have b : (gB i : ℝ) ^ 2 ≤ T.width (QQ i n e) ^ 2 := pow_le_pow_left₀ (by linarith) hw 2
    have c : 1 ≤ (QQ i n e).s ^ (2 * P.σ) := Real.one_le_rpow s1 (by linarith [hy.σ])
    have c0 : 0 ≤ P.C₀ := by by_contra hc; push_neg at hc; nlinarith [hy.C, sq_nonneg (gB i : ℝ)]
    have d : P.C₀ * (gB i : ℝ) ^ 2 ≤ mult * P.C₀ * (QQ i n e).s ^ (2 * P.σ) * T.width (QQ i n e) ^ 2 := by
      calc P.C₀ * (gB i : ℝ) ^ 2 = 1 * P.C₀ * 1 * (gB i : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [max_eq_left (by linarith [hy.C]), mul_zero]
theorem condQ (hP : 0 ≤ P.h₀) : CondQ P (QQ i n e) (rr i n e κ) := fun T _ => by
  have : nAdded (QQ i n e) (rr i n e κ) T = 0 := by
    unfold nAdded
    have : ((onTile (QQ i n e) (rr i n e κ) T).filter fun a => a.kind = .added) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha
      have := (on_sub _ _ _).subset ha
      simp only [rr, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp [aL, aR']
    rw [this]; rfl
  rw [this]; unfold κad; push_cast; positivity
#print axioms regF
#print axioms sepC
#print axioms rootT
end FH.R4
