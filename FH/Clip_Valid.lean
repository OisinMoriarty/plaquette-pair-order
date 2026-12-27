/-
The clipped history is a legal exterior for all insertions accepted by
the original ExtV, including repeated and simultaneous units. The merge
preserves the final word of the entire surrounding history.
-/
import FH.Clip_Track
open FH.R4 FH.HX.Cu FH.HX.Sh
noncomputable section
namespace FH.RiskH.Clip
open Classical
variable {Q : Box} {lam : Record} {h : History} {l : List Timed}
  {x : Site} {t : ℝ} {a : Timed}

theorem restore (f : Fit Q lam h) {w v : Word} (hw : run h.acts h.w = some w)
    (u : InBox Q l) (hv : run (chron l) lam.wlo = some v)
    (hend : ∀ x ∈ Q.sites, v x = lam.whi x) :
    run (chron ((outer Q h).acts ++ l)) h.w = some w := by
  apply (run_ch _ _ _).mpr
  intro x
  have old := (run_ch _ _ _).mp hw x
  by_cases hx : x ∈ Q.sites
  · have begin : ch (early Q (alx x h.acts)) (h.w x) = some (lam.wlo x) :=
      (word_ch f.sorted hw Q.t0 x).trans (congrArg some (f.lo x hx))
    have mid : ch (alx x (chron l)) (lam.wlo x) = some (lam.whi x) :=
      ((run_ch _ _ _).mp hv x).trans (congrArg some (hend x hx))
    have endQ := word_ch f.sorted hw Q.t1 x
    rw [f.hi x hx] at endQ
    rw [split_at _ (alx_sorted f.sorted x) Q.t1,ch_append,endQ,Option.bind_some] at old
    rw [inside u f.sorted hx,ch_append,ch_append,begin,Option.bind_some,mid,Option.bind_some]
    exact old
  · rw [off u f.sorted hx]
    exact old

theorem valid (f : Fit Q lam h) : ExtV Q lam (outer Q h) := by
  intro acts inb can
  obtain ⟨w,hw⟩ := f.legal
  obtain ⟨v,hv,he⟩ := can
  exact Option.isSome_iff_exists.mpr ⟨w,restore f hw inb hv he⟩

theorem exterior (f : Fit Q lam h) : FHGR.U.ExtOk (.cond (outer Q h) []) Q lam :=
  ⟨fits f,valid f,fun _ hp => (List.not_mem_nil hp).elim⟩

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.exterior
