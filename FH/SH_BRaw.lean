/-
  Operation B, the virtual root of a raw shell cell. Keep the actual
  record order, but restrict to one face. Thus RawFrom uses equality of
  lists even when the copied cut events appear in a different order.
-/
import FH.SH_BClock
import FH.D_CiteMain17
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.KG Finset
variable {Q W : Box} {l w : Record} {f : Face} {P : Params} {m : ℕ} {hm : 0 < m} {r : CellRec}
    {t t' : Fin r.n → ℝ} {CH a ε : ℝ} {v : V3_D} {c : DConst} {S : State}

def raw (w : Record) (f : Face) : Record := { w with acts := side w f }
theorem raw_half (hw : ∀ b ∈ w.acts, b.kind = .half) (f : Face) :
    ∀ b ∈ (raw w f).acts, b.kind = .half :=
  fun b hb => hw b (List.mem_filter.1 hb).1

theorem no_add (hw : ∀ b ∈ w.acts, b.kind = .half) : w.added = [] := by
  exact List.filter_eq_nil_iff.2 fun b hb => by simp [hw b hb]

theorem no_add_Q (hw : ∀ b ∈ w.acts, b.kind = .half) (hp : 0 ≤ P.h₀) (W : Box) :
    CondQ P W w := by
  intro T _
  have e : nAdded W w T = 0 := by
    unfold nAdded
    rw [List.filter_eq_nil_iff.2 fun b hb => by simp [hw b (List.mem_filter.1 hb).1]]
    rfl
  rw [e, Nat.cast_zero, κad]
  positivity

theorem raw_clock (hw : ∀ b ∈ w.acts, b.kind = .half) (f : Face) :
    (raw w f).clock = clock w f := by
  rw [Record.clock, List.filter_eq_self.2 (fun b hb => by simp [raw_half hw f b hb])]
  rfl

theorem raw_tile (W : Box) (w : Record) (f : Face) (T : Tile) :
    onTile W (raw w f) T = if T.f = f then onTile W w T else [] := by
  classical
  unfold onTile raw side
  simp only [List.filter_filter]
  by_cases h : T.f = f
  · rw [if_pos h]
    refine List.filter_congr fun x _ => ?_
    simp [h]; exact fun e _ => e
  · rw [if_neg h]
    refine List.filter_eq_nil_iff.2 fun x _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun p => h (p.1.1.symm.trans p.2)

theorem raw_from (B : ℕ) (W : Box) (w : Record) (f : Face) :
    RawFrom B W (raw w f) W w {f} := by
  intro T hT h
  exact ⟨T, hT, rfl, rfl, rfl, by rw [raw_tile, if_pos (mem_singleton.1 h)],
    fun _ => rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Quantities invariant under translation and permutation on a face. -/
structure Copy (P : Params) (Q : Box) (l : Record) (W : Box) (w : Record) (f : Face) : Prop where
  s : W.s = Q.s
  len : W.len = Q.len
  times : (clock w f).Perm ((clock l f).map fun x => x + (W.t0 - Q.t0))
  kp : ∀ T : Tile, T.f = f → KP W w T = KP Q l T
  flux : ∀ T : Tile, T.f = f → FH.flux P W w T = FH.flux P Q l T
  bad : ∀ T : Tile, T.f = f → (Bad P P.h₀ W w T ↔ Bad P P.h₀ Q l T)

namespace Copy
theorem KP_le (h : Copy P Q l W w f) (T : Tile) : KP W (raw w f) T ≤ KP Q l T := by
  rw [KP, raw_tile]
  split_ifs with e
  · exact (h.kp T e).le
  · exact Nat.zero_le _

theorem cnt (h : Copy P Q l W w f) (hQ : Q.OnLattice) (hl : FeetOn Q l) (j : ℕ) :
    ∑ T ∈ tilesAt j, KP W (raw w f) T ≤ l.acts.length := by
  refine (sum_le_sum fun T _ => h.KP_le T).trans ?_
  simp only [FH.Fin.KP_eq]
  rw [onSum_level hQ _ hl]
  simp

theorem plane (h : Copy P Q l W w f) (hw : ∀ b ∈ w.acts, b.kind = .half)
    {q : ℝ} (hq : qAp P W.s ≤ q) (hfb : FaceBounds P CH a m q Q l) :
    ∀ x ∈ (raw w f).clock, ∀ i ≤ 2 ^ lastLevel P.B W.s, qAp P W.s ≤ |x - tplane W (lastLevel P.B W.s) i| := by
  rw [raw_clock hw]
  intro x hx i hi
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (h.times.mem_iff.1 hx)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  rw [h.s] at hi
  have he : b.t + (W.t0 - Q.t0) - tplane W (lastLevel P.B W.s) i =
      b.t - tplane Q (lastLevel P.B Q.s) i := by rw [tplane, tplane, h.s, h.len]; ring
  rw [he]; exact hq.trans (hfb.plane b (List.mem_filter.1 hb).1 i hi)

theorem root (h : Copy S.P (cutBox m hm r.y) (r.data t t') W w f)
    (hw : ∀ b ∈ w.acts, b.kind = .half) (hr : CellRecOk S CH a ε m hm v r)
    (ht : t ∈ r.times) (ht' : t' ∈ r.times) (hd : b₀ ∣ m) (hq : qAp S.P m ≤ qpr S.P m / 2) :
    RootTests S.P 1 (1 * S.P.C₀) (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ)^3))
      (a ^ 2 * (m : ℝ)^3) W (raw w f) := by
  classical
  have g := geo_of hr
  have fb := hr.bounds t ht t' ht'
  have hs : W.s = m := h.s
  have hQ : (cutBox m hm r.y).OnLattice := ⟨by simp [cutBox], by simp [cutBox], hd, hd⟩
  have hp := h.plane hw (by rw [hs]; exact hq) fb
  have hn : (raw w f).clock.Nodup := by
    rw [raw_clock hw]
    exact h.times.nodup_iff.2 ((clock_unique g ht ht' f).map (fun _ _ he => add_right_cancel he))
  refine ⟨?_, ⟨⟨hn, capOrd_of_nocap (fun b hb => by rw [raw_half hw f b hb]; decide)⟩, hp⟩, ?_, ?_⟩
  · unfold test2
    simp only [one_mul, hs]
    exact le_trans (by exact_mod_cast h.cnt hQ (data_feet g ht ht') (lastLevel S.P.B m)) fb.cnt
  · rw [raw_clock hw, gaps_order h.times, gaps_shift, hs, one_mul]
    exact le_trans (logp_sum (by unfold qAp; positivity) hq _) (fb.gap f)
  · have ea : allTiles S.P.B W = allTiles S.P.B (cutBox m hm r.y) := by simp [allTiles, h.s]
    have ew : ∀ T : Tile, T.width W = T.width (cutBox m hm r.y) := fun T => by rw [Tile.width, Tile.width, h.s]
    rw [ea, one_mul, h.s]
    simp only [ew]
    refine le_trans ?_ fb.t7
    refine sum_le_sum fun T _ => ?_
    have ht : 0 ≤ T.width (cutBox m hm r.y) := by unfold Tile.width; simp only [cutBox]; positivity
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub (by exact_mod_cast h.KP_le T) le_rfl)) ht
end Copy
#print axioms raw_from
#print axioms Copy.root
end FH.QG.SH.B
