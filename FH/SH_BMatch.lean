/-
  Copies need agree only on the wall at issue. The other walls of the
  shell cell may be unrelated. Order in the record is immaterial but
  chronological initial and final segments are preserved.
-/
import FH.SH_BShift
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.QF FH.KG FH.HX.Cu Finset Classical
variable {Q W : Box} {l w : Record} {f : Face} {z : Site} {P : Params}

def moveBy (z : Site) (δ : ℝ) (b : Action) := b.shiftBy z.1 z.2 δ
theorem ts_by (z : Site) (δ : ℝ) (b : Action) : (moveBy z δ b).t = b.t + δ := rfl
theorem dn_by (z : Site) (δ : ℝ) (l : List Action) :
    sumDn (l.map (moveBy z δ)) = sumDn l := by rw [sumDn, sumDn, List.map_map]; rfl
theorem dn_perm {l l' : List Action} (h : l.Perm l') : sumDn l = sumDn l' := (h.map _).sum_eq

theorem tile_side (Q : Box) (l : Record) (T : Tile) :
    onTile Q l T = (side l T.f).filter (fun b => decide (b.foot ∈ T.region Q)) := by
  rw [onTile, side, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  simp [Bool.and_comm]

/-- The exact geometric input. No estimates are part of this predicate. -/
structure Wall (Q : Box) (l : Record) (W : Box) (w : Record) (f : Face) (z : Site) : Prop where
  shift : Shift Q W z
  acts : (side w f).Perm ((side l f).map (moveBy z (W.t0 - Q.t0)))
  lo : f = .tlo → ∀ x ∈ Q.sites, w.wlo (R3.eAdd z x) = l.wlo x
  hi : f = .thi → ∀ x ∈ Q.sites, w.whi (R3.eAdd z x) = l.whi x

namespace Wall
theorem time (h : Wall Q l W w f z) :
    (clock w f).Perm ((clock l f).map fun x => x + (W.t0 - Q.t0)) := by
  rw [clock, clock, List.map_map]
  have e := h.acts.map (·.t)
  rw [List.map_map] at e
  exact e

theorem tile (h : Wall Q l W w f z)
    (hc : ∀ b ∈ l.acts, b.foot = faceFoot b.f b.u.x b.t) (T : Tile) (hf : T.f = f) :
    (onTile W w T).Perm ((onTile Q l T).map (moveBy z (W.t0 - Q.t0))) := by
  rw [tile_side, tile_side, hf]
  refine (h.acts.filter _).trans ?_
  rw [List.filter_map]
  exact List.Perm.of_eq (congrArg (List.map _) (List.filter_congr fun b hb => by
    obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
    have eb : b.f = T.f := (of_decide_eq_true hb2).trans hf.symm
    simp only [Function.comp_apply, hc b hb1, moveBy, Action.shiftBy, eb]
    exact decide_eq_decide.2 (h.shift.region T b.u.x b.t)))

theorem flux_eq (h : Wall Q l W w f z)
    (hc : ∀ b ∈ l.acts, b.foot = faceFoot b.f b.u.x b.t) (T : Tile) (hf : T.f = f) :
    flux P W w T = flux P Q l T := by
  have he := (dn_perm (h.tile hc T hf)).trans (dn_by _ _ _)
  unfold flux
  rw [he]
  cases e : T.f <;> dsimp only
  · have ht : T.f.temporal = true := by rw [e]; rfl
    rw [h.shift.count_eq ht (h.lo (hf.symm.trans e)), h.shift.sites ht, card_map]
  · have ht : T.f.temporal = true := by rw [e]; rfl
    rw [h.shift.count_eq ht (h.hi (hf.symm.trans e)), h.shift.sites ht, card_map]

theorem initial (h : Wall Q l W w f z)
    (hc : ∀ b ∈ l.acts, b.foot = faceFoot b.f b.u.x b.t) (T : Tile) (hf : T.f = f) (θ : ℝ) :
    sumDn ((onTile W w T).filter fun b => decide (b.t < θ)) =
      sumDn ((onTile Q l T).filter fun b => decide (b.t < θ - (W.t0 - Q.t0))) := by
  rw [dn_perm ((h.tile hc T hf).filter _), List.filter_map, dn_by]
  congr 1
  exact List.filter_congr fun b _ => decide_eq_decide.2 (by simp [ts_by, lt_sub_iff_add_lt])

theorem final_seg (h : Wall Q l W w f z)
    (hc : ∀ b ∈ l.acts, b.foot = faceFoot b.f b.u.x b.t) (T : Tile) (hf : T.f = f) (θ : ℝ) :
    sumDn ((onTile W w T).filter fun b => decide (θ ≤ b.t)) =
      sumDn ((onTile Q l T).filter fun b => decide (θ - (W.t0 - Q.t0) ≤ b.t)) := by
  rw [dn_perm ((h.tile hc T hf).filter _), List.filter_map, dn_by]
  congr 1
  exact List.filter_congr fun b _ => decide_eq_decide.2 (by simp [ts_by])

theorem bad_iff (h : Wall Q l W w f z)
    (hc : ∀ b ∈ l.acts, b.foot = faceFoot b.f b.u.x b.t) (T : Tile) (hf : T.f = f) :
    Bad P P.h₀ W w T ↔ Bad P P.h₀ Q l T := by
  have ew : T.width W = T.width Q := by rw [Tile.width, Tile.width, h.shift.s]
  unfold Bad
  rw [ew, h.flux_eq hc T hf]
  by_cases ht : T.f.temporal = true
  · rw [if_pos ht, if_pos ht]
    have cn : (T.sites W).card = (T.sites Q).card := by rw [h.shift.sites ht, card_map]
    by_cases hb : T.f = .tlo
    · have hw := h.lo (hf.symm.trans hb)
      simp only [if_pos hb, h.shift.count_eq ht hw, cn, h.shift.mobile ht hw]
    · have he : T.f = .thi := by revert ht hb; cases T.f <;> simp [Face.temporal]
      have hw := h.hi (hf.symm.trans he)
      simp only [if_neg hb, h.shift.count_eq ht hw, cn, h.shift.mobile ht hw]
  · rw [if_neg ht, if_neg ht]
    constructor
    · rintro ⟨θ, hθ⟩
      rw [h.initial hc T hf θ, h.final_seg hc T hf θ] at hθ
      exact ⟨_, hθ⟩
    · rintro ⟨θ, hθ⟩
      refine ⟨θ + (W.t0 - Q.t0), ?_⟩
      rw [h.initial hc T hf, h.final_seg hc T hf, add_sub_cancel_right]
      exact hθ

theorem copy (h : Wall Q l W w f z)
    (hc : ∀ b ∈ l.acts, b.foot = faceFoot b.f b.u.x b.t) : Copy P Q l W w f := by
  refine ⟨h.shift.s, h.shift.len, h.time, fun T hf => ?_, h.flux_eq hc, h.bad_iff hc⟩
  exact (h.tile hc T hf).length_eq.trans (List.length_map _)
end Wall

theorem copy_cell {m : ℕ} {hm : 0 < m} {r : CellRec} {t t' : Fin r.n → ℝ}
    (h : Wall (cutBox m hm r.y) (r.data t t') W w f z) :
    Copy P (cutBox m hm r.y) (r.data t t') W w f := by
  refine h.copy fun b hb => ?_
  rcases data_cases hb with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl

#print axioms copy_cell
end FH.QG.SH.B
