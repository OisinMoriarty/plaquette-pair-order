/-
FH.S4_Fill (checker S4): `RegFace`, `RawBox`, `Regular`, `RawEmb`, `SepC`, `RootTests`, `CondQ`, `FillOk`, `Grid17Ok` for the cells of FH.S4_Cube.
No axioms, no `sorry`.
-/
import FH.S4_Cube
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S4
open FH FH.DR FH.X FH.R4 FH.Fin
variable {i n e κ : ℕ} {q g : ℤ} {P : Params} {h : ℝ}
theorem notB {k : Ix} {T : Tile} (hf : T.f ∉ II e k) : ¬ IsB n k T := by
  rintro ⟨rfl, hh⟩; refine hf (mem_II.2 ?_); rcases hh with rfl | rfl <;> exact (rfl : (0 : ℕ) = 0)
theorem regF2 (hz : Hz i n e κ q g P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) {f : Face} (hf : f ∉ II e k) :
    RegFace pal2 P (cel i n k) (rc2 i n e κ q g ts k) f (an i q f) where
  lat ht T hT hTf := by
    have := (regF hz.hy hts hk hf).lat ht T hT hTf
    unfold StdLateral at this ⊢; rw [on2_std ts (by rw [hTf]; exact hf)]; exact this
  tem ht T hT hTf := by
    rw [hz.hy.B, ll_c] at hT
    obtain ⟨j1, k1, k2⟩ := mem_tilesAt_D.1 hT
    have htf : T.f.temporal = true := by rw [hTf]; exact ht
    have hw : (if f = .tlo then (rc2 i n e κ q g ts k).wlo else (rc2 i n e κ q g ts k).whi) = wq i n e q 0 := by
      split_ifs with a
      · unfold rc2; dsimp only; rw [if_neg]; intro hc; exact hf (by rw [a]; exact mem_II.2 hc)
      · rfl
    rw [hw]
    have mem : T ∈ allTiles (gB i) (cel i n k) := Finset.mem_biUnion.2 ⟨n, by rw [ll_c]; exact Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
    have es := em_sites (i := i) hk j1.le (by rw [j1]; exact k1) (by rw [j1]; exact k2) htf
    obtain ⟨e1, e2, e3⟩ := mem_tilesAt_D.1 (em_elem hk hT)
    refine ⟨0, fun x hx => ?_⟩
    have E := (sw_elem (i := i) (n := n) (e := e) (δ := dl q 0) (fun k => (dl_le q 0 k).trans hz.sz0.h) (T := R4.em e k T) htf e1 e2 e3).1
    unfold NP at E ⊢; rw [es] at E; unfold wq; rw [E]
    rw [← es] at hx ⊢
    exact sw_on (i := i) (n := n) (e := e) _ (T := R4.em e k T) htf e1 e2 e3 hx
  r1 T hT hTf := by
    rw [hz.hy.B] at hT; rw [← hTf]; exact flux2 hz ts hk hT (notB (e := e) (by rw [hTf]; exact hf))
theorem cel_top (k : Ix) (f : Face) (hf : f.temporal = true) : (top f).sites (cel i n k) = (cel i n k).sites := by
  ext x; rw [FH.DR.mem_sites]; exact ⟨fun h => h.1, fun h => ⟨h, site_root f hf x h⟩⟩
theorem net2 (hz : Hz i n e κ q g P h) (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) : netCount (cel i n k) (rc2 i n e κ q g ts k) = 0 ∧ netParity (cel i n k) (rc2 i n e κ q g ts k) = 0 := by
  have nb : ∀ f, ¬ IsB n k (top f) := fun f hh => by
    have := hz.n1; rcases hh.2 with h | h <;> · have := congrArg Tile.j h; simp only [top, tb] at this; omega
  have A : ∀ f : Face, f.temporal = true → ((count (cel i n k).sites (if f = .tlo then (rc2 i n e κ q g ts k).wlo else (rc2 i n e κ q g ts k).whi) : ℤ) : ℝ) = (cel i n k).sites.card + q / (gB i : ℝ) ^ 2 * (top .tlo).width (cel i n k) ^ 2 := fun f hf => by
    have := exc hz ts hk (top_mem (gB i) (cel i n k) f) hf (nb f)
    unfold NP at this; rw [cel_top k f hf] at this; rw [show (top .tlo).width (cel i n k) = (top f).width (cel i n k) from rfl]
    rw [← this, show (top f).f = f from rfl]; ring
  have B : ∀ f : Face, f.temporal = true → parity (cel i n k).sites (if f = .tlo then (rc2 i n e κ q g ts k).wlo else (rc2 i n e κ q g ts k).whi) = 0 := fun f hf => by
    rw [← cel_top k f hf]
    unfold rc2; dsimp only; split_ifs
    · exact (wq_cel hz.sz hk (top_mem (gB i) (cel i n k) f) hf).2.1
    · exact (wq_cel hz.sz0 hk (top_mem (gB i) (cel i n k) f) hf).2.1
    · exact (wq_cel hz.sz0 hk (top_mem (gB i) (cel i n k) f) hf).2.1
  have a1 := A .tlo rfl; have a2 := A .thi rfl
  have b1 := B .tlo rfl; have b2 := B .thi rfl
  simp only [if_true, reduceCtorEq, if_false] at a1 a2 b1 b2
  have s1 : sumDn (rc2 i n e κ q g ts k).acts = 0 := by unfold rc2 rc pn; dsimp only; split_ifs <;> simp [sumDn, aL, aR', pA, pB, Unit1.dn, Letter.n]
  have s2 : ((rc2 i n e κ q g ts k).acts.map fun a => a.u.dpar).sum = 0 := by unfold rc2 rc pn; dsimp only; split_ifs <;> simp [aL, aR', pA, pB, Unit1.dpar, Letter.par]
  constructor
  · unfold netCount; rw [s1]
    have : ((count (cel i n k).sites (rc2 i n e κ q g ts k).whi : ℤ) : ℝ) = (count (cel i n k).sites (rc2 i n e κ q g ts k).wlo : ℤ) := by rw [a1, a2]
    have : count (cel i n k).sites (rc2 i n e κ q g ts k).whi = count (cel i n k).sites (rc2 i n e κ q g ts k).wlo := by exact_mod_cast this
    omega
  · unfold netParity; rw [s2, b1, b2]; simp
theorem wf2 {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) : WellFormed (cel i n k) (rc2 i n e κ q g ts k) := by
  intro a ha
  rcases List.mem_append.1 (show a ∈ (rc i n e κ ts k).acts ++ pn i n κ k from ha) with h | h
  · exact rc_wf hts hk a h
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := mem_pn h
  have p := hh_ge (i := i) (n := n)
  have pr : (256 : ℝ) ≤ hh i n := by exact_mod_cast p
  have t0 : (cel i n k).t0 = 1 / 2 := by simp [cel, h3]
  have t1 : (cel i n k).t1 = 1 / 2 + hh i n := by simp [Box.t1, cel, h3]
  have s : ((0, ((κ * hh i n : ℕ) : ℤ) + 8) : Site) ∈ (cel i n k).sites := by rw [mem_cel, h1, h2]; push_cast; omega
  rcases h with rfl | rfl
  · exact ⟨s, by rw [t0]; norm_num [pA], by rw [t1]; simp only [pA]; linarith, fun h => by simp [pA] at h, fun h => absurd rfl h⟩
  · exact ⟨s, by rw [t0]; norm_num [pB], by rw [t1]; simp only [pB]; linarith, fun h => by simp [pB] at h, fun h => absurd rfl h⟩
theorem rawBox2 (hz : Hz i n e κ q g P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) : RawBox pal2 P h (cel i n k) (rc2 i n e κ q g ts k) (II e k) (an i q) where
  wf := wf2 hts hk
  std _ hf := regF2 hz hts hk hf
  net := (net2 hz ts hk).1
  par := (net2 hz ts hk).2
  opp := II_opp hz.hy.e1 k
  root T hT _ := good2 hz ts hk (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT⟩) fun hh => by
    have a := (mem_tilesAt_D.1 hT).1; have := hz.n1; rcases hh.2 with h | h <;> · rw [h] at a; simp only [tb] at a; omega
theorem pn0 {k : Ix} (hI : II e k = ∅) : pn i n κ k = [] := by
  unfold pn; rw [if_neg]; rintro ⟨h, -⟩; have : Face.x1lo ∈ II e k := mem_II.2 h; rw [hI] at this; simp at this
theorem regular2 (hz : Hz i n e κ q g P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) (hI : II e k = ∅) : Regular pal2 P (cel i n k) (rc2 i n e κ q g ts k) (an i q) where
  wf := wf2 hts hk
  half a ha := by unfold rc2 at ha; dsimp only at ha; rw [pn0 hI, List.append_nil] at ha; exact rc_half ha
  face f := regF2 hz hts hk (by rw [hI]; simp)
  site := by unfold rc2; dsimp only; rw [pn0 hI, List.append_nil]; exact (regular hz.hy hts hk hI).site
  net := (net2 hz ts hk).1
  par := (net2 hz ts hk).2
theorem foot_row {k : Ix} {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f = .x1lo) {t : ℝ} (ht : t ≤ 1) (h : ((((κ * hh i n : ℕ) : ℤ) + 8 : ℤ) , t) ∈ (Prod.map (fun z : ℤ => (z : ℝ)) (id : ℝ → ℝ)) ⁻¹' T.region (cel i n k)) :
    k.b = κ ∧ k.c = 0 := by
  obtain ⟨h1, h2, h3⟩ := tl hT
  have := reg_top h1 h2 h3 h
  have p : (256 : ℝ) ≤ hh i n := by exact_mod_cast hh_ge
  rw [hf] at this; simp only [Prod.map] at this; push_cast at this
  obtain ⟨⟨a, b⟩, c, -⟩ := this
  constructor
  · have a1 : (k.b : ℝ) < κ + 1 := by by_contra hc; push_neg at hc; nlinarith
    have a2 : (κ : ℝ) < k.b + 1 := by by_contra hc; push_neg at hc; nlinarith
    have a1 : k.b < κ + 1 := by exact_mod_cast a1
    have a2 : κ < k.b + 1 := by exact_mod_cast a2
    omega
  · by_contra hc
    have : (1 : ℝ) ≤ k.c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
    simp only [id] at c; nlinarith
theorem on_raw2 {ts : Fin (2 ^ e) → ℝ} {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f ∈ II e k) :
    onTile (QQ i n e) (rr2 i n e κ q g) (R4.em e k T) = onTile (cel i n k) (rc2 i n e κ q g ts k) T := by
  classical
  obtain ⟨h1, h2, h3⟩ := tl hT
  have R := em_region (i := i) hk h1 h2 h3
  have a1 := on_raw (κ := κ) (ts := ts) hk hT hf
  rw [on2, ← a1]
  have : onTile (QQ i n e) (rr2 i n e κ q g) (R4.em e k T) = onTile (QQ i n e) (rr i n e κ) (R4.em e k T) ++ [pA i n κ, pB i n κ].filter fun a => decide (a.f = T.f ∧ a.foot ∈ T.region (cel i n k)) := by
    unfold onTile rr2; rw [List.filter_append, R]; rfl
  rw [this]; congr 1
  unfold pn; split_ifs with hc
  · rfl
  rw [List.filter_nil, List.filter_eq_nil_iff]
  intro a ha; simp only [decide_eq_true_eq]; rintro ⟨u, v⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have hx : T.f = .x1lo := by rcases ha with rfl | rfl <;> exact u.symm
  have ka : k.a = 0 := by rw [hx, mem_II] at hf; exact hf
  have : k.b = κ ∧ k.c = 0 := by rcases ha with rfl | rfl <;> [exact foot_row hT hx (t := 7 / 8) (by norm_num) v; exact foot_row hT hx (t := 15 / 16) (by norm_num) v]
  exact hc ⟨ka, this⟩
/-- **`RawEmb` (new form)** -/
theorem rawEmb2 {ts : Fin (2 ^ e) → ℝ} {k : Ix} (hk : k.Ok e) : RawEmb (gB i) (QQ i n e) (rr2 i n e κ q g) (cel i n k) (rc2 i n e κ q g ts k) (II e k) (R4.em e k) := fun T hT hf => by
  obtain ⟨h1, h2, h3⟩ := tl hT
  refine ⟨em_mem hk hT, rfl, em_region hk h1 h2 h3, em_width k T, on_raw2 hk hT hf, em_sites hk h1 h2 h3, fun x _ => ⟨fun h => ?_, fun _ => rfl⟩⟩
  rw [h, mem_II] at hf; unfold rc2 rr2; dsimp only; rw [if_pos (show k.c = 0 from hf)]
theorem add2 (ts : Fin (2 ^ e) → ℝ) (k : Ix) : (rc2 i n e κ q g ts k).added = pn i n κ k := by
  have h1 := rc_added (i := i) (n := n) (κ := κ) ts k
  unfold Record.added at h1 ⊢; unfold rc2; dsimp only; rw [List.filter_append, h1, List.nil_append, List.filter_eq_self]
  intro a ha; rw [pn_k ha]; decide
theorem addr : (rr2 i n e κ q g).added = [pA i n κ, pB i n κ] := by simp [rr2, rr, Record.added, aL, aR', pA, pB]
theorem clockr : (rr2 i n e κ q g).clock = [1 / 2 + 1 / 48, 1] := by
  rw [← rr_clock (i := i) (n := n) (e := e) (κ := κ)]; simp [rr2, Record.clock, pA, pB]
theorem pn_t {k : Ix} {a : Action} (h : a ∈ pn i n κ k) : a.t = 7 / 8 ∨ a.t = 15 / 16 := by rcases (mem_pn h).2 with rfl | rfl <;> [left; right] <;> rfl
/-- **`SepC`**, half-actions and added actions on one raw tile -/
theorem sepC2 (hz : Hz i n e κ q g P h) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) : SepC pal2 P 1 (QQ i n e) (rr2 i n e κ q g) (cel i n k) (rc2 i n e κ q g ts k) (II e k) where
  std := by
    have s := (sepC hz.hy hts (κ := κ) hk).std
    refine ⟨fun a ha hf => ?_, ?_⟩
    · rcases List.mem_append.1 (show a ∈ (rc i n e κ ts k).acts ++ pn i n κ k from ha) with h | h
      · have := s.1 a h hf; rwa [rr_clock, ← clockr (q := q) (g := g) (i := i) (n := n) (e := e) (κ := κ)] at this
      · exact absurd (pn_I h) hf.1
    · refine List.pairwise_append.2 ⟨s.2, ?_, fun a _ b hb _ h => absurd (pn_I hb) h.1⟩
      exact List.pairwise_of_forall_mem_list fun a ha b _ h _ => absurd (pn_I ha) h.1
  stdAdded a ha hf b hb := by
    refine LL_rpow.trans ?_
    rcases List.mem_append.1 (show a ∈ (rc i n e κ ts k).acts ++ pn i n κ k from ha) with h | h
    swap; · exact absurd (pn_I h) hf.1
    have bt : 7 / 8 ≤ b.t := by rw [addr] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> norm_num [pA, pB]
    have key : ∀ l, l ≠ 0 → l < 2 ^ e → 1 / 48 ≤ |tm e ts l - b.t| := fun l h0 h1 => by
      obtain ⟨-, r⟩ := tm_mid hts h0 h1
      have : ((l % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : l % 2 ≤ 1)
      rw [le_abs]; right; linarith
    have hk1 := hk.1
    rcases (mem_rc h).2 with rfl | rfl
    · exact key k.a (fun hc => hf.1 (mem_II.2 hc)) hk.1
    · have : k.a + 1 ≠ 2 ^ e := fun hc => hf.1 (mem_II.2 hc)
      exact key (k.a + 1) (by omega) (by omega)
  stdHalf a ha hf := by
    rcases List.mem_append.1 (show a ∈ (rc i n e κ ts k).acts ++ pn i n κ k from ha) with h | h
    · exact rc_half h
    · exact absurd (pn_I h) hf
  planes := (sepC hz.hy hts (κ := κ) hk).planes
  caps a ha hc := by
    rcases List.mem_append.1 (show a ∈ (rc i n e κ ts k).acts ++ pn i n κ k from ha) with h | h
    · rw [rc_half h] at hc; cases hc
    · rw [pn_k h] at hc; cases hc
  pin a ha := by rw [add2] at ha; rcases (mem_pn ha).2 with rfl | rfl <;> rfl
  near a ha := by
    rw [add2] at ha; obtain ⟨⟨h1, h2, h3⟩, h⟩ := mem_pn ha
    rcases h with rfl | rfl <;> simp [pA, pB, faceDepth, cel, h1]
  foot a ha := by rw [add2] at ha; rcases (mem_pn ha).2 with rfl | rfl <;> simp [pA, pB, faceFoot]
  self := by
    rw [add2]; unfold pn; split_ifs
    · refine List.pairwise_pair.2 (LL_rpow.trans ?_); norm_num [pA, pB, le_abs]
    · exact List.Pairwise.nil
  clock a ha t ht := by
    rw [add2] at ha; rw [clockr] at ht; refine LL_rpow.trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases pn_t ha with r | r <;> rw [r] <;> rcases ht with rfl | rfl <;> norm_num [le_abs]
  plane a ha m _ := by
    rw [add2] at ha; refine LL_rpow.trans ?_
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_pn ha
    rw [hz.hy.B, ll_c, cel_tp i n k n m le_rfl, h3]
    have : 1 / 2 + 1 / 48 ≤ a.t ∧ a.t ≤ 1 := by rcases pn_t ha with r | r <;> rw [r] <;> norm_num
    simpa using pl_far (g := gB i) gB_ge this.1 this.2 m
  site := by
    have s := (sepC hz.hy hts (κ := κ) hk).site
    refine List.pairwise_append.2 ⟨s, ?_, fun a _ b hb _ h => absurd (pn_I hb) h⟩
    exact List.pairwise_of_forall_mem_list fun a ha b _ h _ => absurd (pn_I ha) h
theorem KP4 (T : Tile) : KP (QQ i n e) (rr2 i n e κ q g) T ≤ 4 := by unfold KP; exact (on_sub _ _ _).length_le.trans (by simp [rr2, rr])
theorem rootT2 (hz : Hz i n e κ q g P h) {mult T EL ζ : ℝ} (hm : 1 ≤ mult) (hT : 0 ≤ T) (hE : 0 ≤ EL) : RootTests P mult (mult * P.C₀) ζ EL T (QQ i n e) (rr2 i n e κ q g) := by
  have hy := hz.hy
  have s1 := QQ1 (i := i) (n := n) (e := e)
  have gg : (256 : ℝ) ≤ gB i := by exact_mod_cast gB_ge
  obtain ⟨-, r3, r4, -⟩ := rootT (κ := κ) hy (ζ := ζ) hm hT hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold test2; dsimp only; rw [hy.B, ll_Q]
    have a : ((∑ T ∈ tilesAt (n + e), KP (QQ i n e) (rr2 i n e κ q g) T : ℕ) : ℝ) ≤ 24 * 4 ^ (n + e) := by
      have : ∑ T ∈ tilesAt (n + e), KP (QQ i n e) (rr2 i n e κ q g) T ≤ (tilesAt (n + e)).card * 4 := by
        refine (Finset.sum_le_card_nsmul _ _ 4 fun T _ => KP4 T).trans (by simp)
      have b := card_tilesAt (n + e)
      calc _ ≤ (((tilesAt (n + e)).card * 4 : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ _ := by push_cast; linarith
    have b : (24 : ℝ) * 4 ^ (n + e) ≤ (QQ i n e).s ^ (2 : ℝ) := by
      rw [Real.rpow_two]; show _ ≤ ((LL i n e : ℕ) : ℝ) ^ 2
      have e4 : (4 : ℝ) ^ (n + e) = (2 ^ (n + e)) ^ 2 := by rw [← pow_mul, mul_comm (n + e) 2, pow_mul]; norm_num
      unfold LL; push_cast; rw [mul_pow, e4]
      have g2 : (24 : ℝ) ≤ (gB i : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right g2 (sq_nonneg _)
    have c : (QQ i n e).s ^ (2 : ℝ) ≤ (QQ i n e).s ^ (2 + 3 * P.σ) := Real.rpow_le_rpow_of_exponent_le s1 (by linarith [hy.σ])
    have d : 0 ≤ (QQ i n e).s ^ (2 + 3 * P.σ) := by positivity
    exact (a.trans b).trans (c.trans (le_mul_of_one_le_left d hm))
  · unfold test3 at r3 ⊢; rw [clockr]; rw [rr_clock] at r3
    refine ⟨⟨r3.1.1, (capOrd_caps ?_ r3.1.2 : CapOrd P.B (QQ i n e) (rr2 i n e κ q g))⟩, r3.2⟩
    unfold Record.caps; show ((rr i n e κ).acts ++ [pA i n κ, pB i n κ]).filter _ = _
    rw [List.filter_append]; simp [pA, pB]
  · rw [clockr]; rwa [rr_clock] at r4
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)) hE
    have hw := width_Q (hy.B ▸ (Finset.mem_filter.1 hT).1)
    have a : (KP (QQ i n e) (rr2 i n e κ q g) T : ℝ) ≤ 4 := by exact_mod_cast KP4 T
    have b : (gB i : ℝ) ^ 2 ≤ T.width (QQ i n e) ^ 2 := pow_le_pow_left₀ (by linarith) hw 2
    have c : 1 ≤ (QQ i n e).s ^ (2 * P.σ) := Real.one_le_rpow s1 (by linarith [hy.σ])
    have c0 : 0 ≤ P.C₀ := by by_contra hc; push_neg at hc; nlinarith [hy.C, sq_nonneg (gB i : ℝ)]
    have d : P.C₀ * (gB i : ℝ) ^ 2 ≤ mult * P.C₀ * (QQ i n e).s ^ (2 * P.σ) * T.width (QQ i n e) ^ 2 := by
      calc P.C₀ * (gB i : ℝ) ^ 2 = 1 * P.C₀ * 1 * (gB i : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [max_eq_left (by linarith [hz.C4]), mul_zero]
theorem condQ2 (hz : Hz i n e κ q g P h) : CondQ P (QQ i n e) (rr2 i n e κ q g) := fun T hT => by
  rw [hz.hy.B] at hT
  have a : nAdded (QQ i n e) (rr2 i n e κ q g) T ≤ 2 := by
    have : nAdded (QQ i n e) (rr2 i n e κ q g) T ≤ (rr2 i n e κ q g).added.length := by
      unfold nAdded Record.added; exact ((on_sub _ _ _).filter _).length_le
    rwa [addr] at this
  have a : (nAdded (QQ i n e) (rr2 i n e κ q g) T : ℝ) ≤ 2 := by exact_mod_cast a
  have p : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  have b := pow_le_pow_left₀ p.le (width_Q hT) 2
  have h0 : 0 ≤ P.h₀ := by by_contra hc; push_neg at hc; nlinarith [hz.hQ, sq_nonneg (gB i : ℝ)]
  have := mul_le_mul_of_nonneg_left b h0
  unfold κad; linarith [hz.hQ]
#print axioms rawBox2
#print axioms rawEmb2
#print axioms sepC2
#print axioms rootT2
end FH.S4
