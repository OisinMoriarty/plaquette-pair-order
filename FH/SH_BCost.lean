/-
  A copied face inherits the D.10.3 tests with no factor lost. At a good
  tile hfun is quadratic, so the full visited sum is bounded by trace.
-/
import FH.SH_BRaw
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.KG Finset
variable {Q W : Box} {l w : Record} {f : Face} {P : Params} {m : ℕ} {hm : 0 < m} {r : CellRec}
    {t t' : Fin r.n → ℝ} {CH a ε q Csep : ℝ} {v : V3_D} {c : DConst} {S : State} {Pal : Palette}

namespace Copy
theorem tiles (h : Copy P Q l W w f) : allTiles P.B W = allTiles P.B Q := by simp only [allTiles, h.s]
theorem width (h : Copy P Q l W w f) (T : Tile) : T.width W = T.width Q := by rw [Tile.width, Tile.width, h.s]

theorem wd (h : Copy P Q l W w f) (hb : FaceBounds P CH a m q Q l)
    {T : Tile} (h1 : T ∈ allTiles P.B W) (h2 : T.f ∈ ({f} : Finset Face))
    (h3 : Bad P P.h₀ W w T) : T.width W < (m : ℝ) ^ (1 - 14 * P.σ) := by
  rw [h.tiles] at h1
  rw [h.width]
  exact hb.bigbad T h1 ((h.bad T (mem_singleton.1 h2)).1 h3)

theorem root_good (h : Copy P Q l W w f) (hb : FaceBounds P CH a m q Q l)
    (hm : (1 : ℝ) ≤ m) (hs : 0 < P.σ) (hq : Q.s = m) :
    ∀ T ∈ tilesAt 0, T.f ∈ ({f} : Finset Face) → ¬ Bad P P.h₀ W w T := by
  intro T ht hf hbad
  have h1 : T ∈ allTiles P.B W := mem_biUnion.2 ⟨0, mem_range.2 (Nat.succ_pos _), ht⟩
  have hlt := h.wd hb h1 hf hbad
  rw [Tile.width, (mem_tilesAt_D.1 ht).1, pow_zero, div_one, h.s, hq] at hlt
  exact hlt.not_ge (Real.rpow_le_self_of_one_le hm (by linarith))

theorem volume (h : Copy P Q l W w f) (hb : FaceBounds P CH a m q Q l) (h0 : 0 < Q.s) :
    badVol P P.h₀ W w {f} ≤ (m : ℝ) ^ (-(9 * P.σ)) * (a ^ 2 * (m : ℝ)^3) := by
  classical
  refine le_trans ?_ hb.badvol
  unfold badVol
  simp only [h.tiles, h.width]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => by unfold Tile.width; positivity)
  intro T ht
  obtain ⟨ht, hf, hbad⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨ht, (h.bad T (mem_singleton.1 hf)).1 hbad⟩

theorem visited (h : Copy P Q l W w f) (hb : FaceBounds P CH a m q Q l) (h0 : 0 < Q.s)
    (hh : P.h₀ ≤ 1) : rawSum P P.h₀ W w {f} ≤ CH * (a^2 * (m : ℝ)^3) := by
  classical
  refine le_trans ?_ hb.trace
  unfold rawSum
  rw [h.tiles]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun T : Tile => T.f ∈ ({f} : Finset Face) ∧ ¬ Bad P P.h₀ W w T) (allTiles P.B Q))
    (fun T _ _ => ?_))
  · refine sum_le_sum fun T hT => ?_
    obtain ⟨ht, hf, hgood⟩ := mem_filter.1 hT
    have e : T.f = f := mem_singleton.1 hf
    have hr : 0 < T.width Q := by unfold Tile.width; positivity
    have hf1 := flux_le_of_good ((h.bad T e).not.1 hgood)
    have hf2 : |FH.flux P Q l T / T.width Q ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < T.width Q ^ 2), div_le_iff₀ (by positivity)]
      exact hf1.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    rw [h.flux T e, h.width, hfun_small hf2]
    exact le_of_eq (by field_simp)
  · exact mul_nonneg (by unfold Tile.width; positivity) (hfun_nonneg _)

theorem box (h : Copy S.P (cutBox m hm r.y) (r.data t t') W w f)
    (hr : CellRecOk S CH a ε m hm v r) (ht : t ∈ r.times) (ht' : t' ∈ r.times) (hs : 0 < S.P.σ)
    (hw : WellFormed W w) (hn : netCount W w = 0) (hp : netParity W w = 0)
    {u : Face → ℝ} (hstd : ∀ g ≠ f, RegFace Pal S.P W w g (u g)) :
    RawBox Pal S.P S.P.h₀ W w {f} u := by
  refine ⟨hw, fun g hg => hstd g (fun e => hg (mem_singleton.2 e)), hn, hp, ?_,
    h.root_good (hr.bounds t ht t' ht') (by exact_mod_cast hm) hs rfl⟩
  cases f <;> simp

end Copy

theorem sep (hw : ∀ b ∈ w.acts, b.kind = .half) (hn : X.SepNew P Csep W (raw w f) W w {f})
    (hs : X.SiteGap Pal w {f}) : X.SepC Pal P Csep W (raw w f) W w {f} := by
  refine ⟨hn, ?_, fun b hb _ => hw b hb, fun i hi => ⟨i, hi, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
  · simp [no_add (raw_half hw f)]
  · intro b hb h; rw [hw b hb] at h; contradiction
  all_goals simp [no_add hw]

/-- The raw alternative used by ShellDat, from a single copied face with
its ordinary boundary and new-time conditions. The root is W itself. -/
theorem raw_ready (hc : Copy S.P (cutBox m hm r.y) (r.data t t') W w f)
    (hw : ∀ b ∈ w.acts, b.kind = .half) (hr : CellRecOk S CH a ε m hm v r)
    (ht : t ∈ r.times) (ht' : t' ∈ r.times) (hd : b₀ ∣ m) (hq : qAp S.P m ≤ qpr S.P m / 2)
    (hP : D1 S.P c) (hs : 0 < S.P.σ) (hwf : WellFormed W w) (hn : netCount W w = 0) (hp : netParity W w = 0)
    {u : Face → ℝ} (hstd : ∀ g ≠ f, RegFace Pal S.P W w g (u g))
    (hnew : X.SepNew S.P Csep W (raw w f) W w {f}) (hsite : X.SiteGap Pal w {f}) :
    (∀ b ∈ (raw w f).acts, b.kind = .half) ∧
    RootTests S.P 1 (1 * S.P.C₀) (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ)^3))
      (a ^ 2 * (m : ℝ)^3) W (raw w f) ∧ CondQ S.P W (raw w f) ∧
    RawFrom S.P.B W (raw w f) W w {f} ∧ w.added = [] ∧ X.SepC Pal S.P Csep W (raw w f) W w {f} ∧
    RawBox Pal S.P S.P.h₀ W w {f} u ∧
    (∀ T ∈ allTiles S.P.B W, T.f ∈ ({f} : Finset Face) → Bad S.P S.P.h₀ W w T →
      T.width W ≤ (m : ℝ) ^ (1 - 14 * S.P.σ)) ∧
    rawSum S.P S.P.h₀ W w {f} ≤ CH * (a ^ 2 * (m : ℝ)^3) ∧
    badVol S.P S.P.h₀ W w {f} ≤ (m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ)^3) := by
  have h0 : 0 < (cutBox m hm r.y).s := by show (0 : ℝ) < m; exact_mod_cast hm
  have hb := hr.bounds t ht t' ht'
  exact ⟨raw_half hw f, hc.root hw hr ht ht' hd hq, no_add_Q (raw_half hw f) hP.h0pos.le W, raw_from _ W w f,
    no_add hw, sep hw hnew hsite, hc.box hr ht ht' hs hwf hn hp hstd,
    fun _ h1 h2 h3 => (hc.wd hb h1 h2 h3).le, hc.visited hb h0 (by linarith [hP.h0le]), hc.volume hb h0⟩

#print axioms raw_ready
end FH.QG.SH.B
