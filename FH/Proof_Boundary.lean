/-
Read the actual exterior. Passing across a seam requires the asserted upper word
before the exterior segment can establish the lower word.
-/
import FH.Proof_OneSite
import FH.Proof_Joined
import FH.CN_Sep
import FH.R6_Cut
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}

open FH.R6.CN (Realized)
variable {z : Pl d}

theorem lower_from_read (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hc : Can J (joined V e ev w ts)) (hx : inS V.1 z)
    (hu : inT V.1 J 0 → vm (joined V e ev w ts) z (mdR J V.1.t1) = e.2.1 z) :
    vl (joined V e ev w ts) z (md J V.1.t0) = e.1 z := by
  classical
  obtain ⟨ω,G,he⟩ := hr
  change HB d J at ω
  change Finset (MkB d J) at G
  change extC V.1 ω.1 G = e at he
  have read0 : vl ω.1 z (md J V.1.t0) = e.1 z := by rw [← he]; exact (if_pos hx).symm
  have read1 : vm ω.1 z (mdR J V.1.t1) = e.2.1 z := by rw [← he]; exact (if_pos hx).symm
  have acts (s : ℝ) (hs : ¬ inT V.1 J s) (a : Ac d) :
      (s,a) ∈ acs (joined V e ev w ts) ↔ (s,a) ∈ acs ω.1 := by
    have hna : ¬ inA V.1 J (s,a) := fun h => hs h.1
    rw [exterior_mem ht ev w hna,ext_acs he]
    exact and_iff_left hna
  have hJ := (md_pos (J:=J) V.1.t0).2
  refine Eq.trans ?_ read0
  by_cases hs : inT V.1 J 0
  · refine seg_vl hc ω.2 (across_lt (cb_len V) hs).le (fun s hlo hhi a _ => acts s ?_ a)
      ((hu hs).trans read1.symm)
    have h0 := (mdR_pos (J:=J) V.1.t1).1.trans_le hlo
    rw [across_iff (cb_len V) hs h0 (hhi.trans_lt hJ)]
    exact not_or.mpr ⟨hhi.not_gt,hlo.not_gt⟩
  · refine seg_vl hc ω.2 (md_pos _).1 (fun s hlo hhi a _ => acts s ?_ a) ?_
    · rcases hlo.eq_or_lt with rfl|hpos
      · exact hs
      rw [straight_iff (cb_len V) hs hpos (hhi.trans_lt hJ)]
      exact fun h => hhi.not_gt h.1
    · rw [vm0 hc,vm0 ω.2]
      have hn : ¬ seam V.1 J z := fun h => hs h.2
      have first : (joined V e ev w ts).1.2.1 z = e.2.2.1.1.2.1 z := if_neg hn
      rw [first,← he]
      exact if_neg hn

omit [NeZero J] in
theorem joined_seam (V : CbB d J) (e : ExB d J) (ev : Fin n → Ev0 V.1)
    (w : SeamW V.1 J d) (ts : Fin n → ℝ) (hz : seam V.1 J z) :
    (joined V e ev w ts).1.2.1 z = w.1 z := by
  classical
  exact if_pos hz

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.lower_from_read
