/-
Translation of all seven ordinary admission tests, including temporal mobility
and both initial and final time segments of spatial tiles.
-/
import FH.Trials_Clock
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Translate
open Classical
open FHG (V3)
variable {Q : Box} {a : Site} {j : ℤ} {l m : Record}
variable {P : Params} {T : Tile} {c : Tol} {H : ℝ≥0∞}

variable (h : Related Q a j l m)
include h

theorem Related.flux_eq (P : Params) (T : Tile) :
    flux P (shift a j Q) m T = flux P Q l T := by
  unfold flux
  rw [dn (h.onT T)]
  by_cases ht : T.f.temporal = true
  · rw [np_eq h.lo ht,np_eq h.hi ht,card_eq ht]
  · cases hf : T.f <;> simp [hf,Face.temporal] at ht ⊢

theorem Related.bad_eq (P : Params) (b : ℝ) (T : Tile) :
    Bad P b (shift a j Q) m T ↔ Bad P b Q l T := by
  unfold Bad
  by_cases ht : T.f.temporal = true
  · rw [if_pos ht,if_pos ht,h.flux_eq]
    have hw : same Q a (if T.f = .tlo then l.wlo else l.whi)
        (if T.f = .tlo then m.wlo else m.whi) := by
      split_ifs
      · exact h.lo
      · exact h.hi
    dsimp only
    rw [np_eq hw ht,card_eq ht,tile_sites ht,mobile_eq (R:=T.sites Q) hw (Finset.filter_subset _ _)]
    rfl
  · rw [if_neg ht,if_neg ht]
    constructor
    · rintro ⟨t,hb⟩
      rw [dn_in (h.onT T) t,dn_fin (h.onT T) t] at hb
      exact ⟨t-j,hb⟩
    · rintro ⟨t,hb⟩
      refine ⟨t+j,?_⟩
      rw [dn_in (h.onT T) (t+j),dn_fin (h.onT T) (t+j),add_sub_cancel_right]
      exact hb

theorem Related.one (h₀ : test1 H Q l) : test1 H (shift a j Q) m :=
  ⟨h.exclude h₀.1,h.cap_len.le.trans h₀.2.1,h.par.trans h₀.2.2.1,
    fun he => h.net.trans (h₀.2.2.2 he)⟩

theorem Related.two (h₀ : test2 P c Q l) : test2 P c (shift a j Q) m := by
  unfold test2
  simp only [h.kp]
  exact h₀

theorem Related.three (h₀ : test3 P Q l) : test3 P (shift a j Q) m := by
  refine ⟨⟨h.clock.nodup_iff.mpr (h₀.1.1.map (fun _ _ e => add_right_cancel e)),h.ord h₀.1.2⟩,?_⟩
  intro t ht k hk
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (h.clock.mem_iff.mp ht)
  rw [time_plane,add_sub_add_right_eq_sub]
  exact h₀.2 u hu k hk

theorem Related.four (h₀ : test4 P c H Q l) : test4 P c H (shift a j Q) m := by
  unfold test4
  rw [shifted_gaps h.clock]
  exact h₀

theorem Related.five (h₀ : test5 P c H Q l) : test5 P c H (shift a j Q) m := by
  unfold test5
  simp only [h.flux_eq]
  exact h₀

theorem Related.six (h₀ : test6 P c H Q l) : test6 P c H (shift a j Q) m := by
  unfold test6
  rw [show Bad P c.h (shift a j Q) m = Bad P c.h Q l from funext fun T => propext (h.bad_eq P c.h T)]
  exact h₀

theorem Related.seven (h₀ : test7 P c H Q l) : test7 P c H (shift a j Q) m := by
  unfold test7
  simp only [h.kp]
  exact h₀

theorem Related.admitted (h₀ : Admitted P H Q l) : Admitted P H (shift a j Q) m := by
  obtain ⟨hw,ha,h1,h2,h3,h4,h5⟩ := h₀
  refine ⟨h.well hw,h.added ha,h.one h1,h.two h2,h.three h3,h.four h4,fun hs => ?_⟩
  exact ⟨h.five (h5 hs).1,h.six (h5 hs).2.1,h.seven (h5 hs).2.2⟩

end FH.RiskH.Translate
#print axioms FH.RiskH.Translate.Related.admitted

