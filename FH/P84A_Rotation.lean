/-
Reindex a closed marked torus history by its word at a real cut. The original initial word is then unique.
-/
import FH.P84A_SiteOrbit
import FH.P84A_CycleWord
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

open FH.DT
variable {i i' j : PA.KT d}

def endIndex (d J : ℕ) (V : Box) (T : List Timed) (i : PA.KT d) :=
  PA.res d (wordAt (perW i) (primary d T) (reduceTime J V.t0))

structure Indexed (d J : ℕ) (V : Box) (T : List Timed) (i j : PA.KT d) : Prop where
  closed : run (primary d T) (perW i) = some (perW i)
  index : endIndex d J V T i = j

theorem before_word {w y : Word} (s : So' Timed.t T) (r : run T w = some y) (t : ℝ) (x : Site) :
    chain (beforeEn t (TV T x)) (w x) = some (wordAt w T t x) := by
  rw [beforeEn,← TV_filter T (fun u => decide (u ≤ t)) x,TV_alx,
    alx_filter x _ (fun u => decide (u ≤ t))]
  exact word_ch s r t x

theorem per_res (w : Word) (hx : x ∈ sites d) : perW (PA.res d w) x = w x :=
  PA.res_eq.mp (PA.res_perW _) x hx

namespace Indexed

theorem anchor (h : Indexed d J V T i j) (hx : x ∈ sites d) :
    Anchored (TV (primary d T) x) (reduceTime J V.t0) (perW i x) (perW j x) := by
  refine ⟨(run_iff _ _ _).mp h.closed x,?_⟩
  rw [before_word (T:=primary d T) (chron_so _) h.closed,← h.index,endIndex,per_res _ hx]

theorem unique (g : Regular d J T) (h : Indexed d J V T i j) (k : Indexed d J V T i' j) : i = i' := by
  have p : PA.res d (perW i) = PA.res d (perW i') :=
    PA.res_eq.mpr (fun x hx => (h.anchor hx).unique (k.anchor hx) (g.standard.srt x))
  rwa [PA.res_perW,PA.res_perW] at p

theorem forward (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T) :
    run (opening d J V T) (perW j) = some (perW j) := by
  refine (run_iff _ _ _).mpr (fun x => ?_)
  by_cases hx : x ∈ p.frame.sites
  · rw [p.list g hx,← perW_red j x]
    exact (h.anchor (red_bx p.pos x)).run (g.standard.srt _)
  rw [p.opening_out hx]
  rfl

theorem current (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T)
    (hx : x ∈ p.frame.sites) (ht : V.t0 ≤ t ∧ t ≤ V.t0+J) :
    wordAt (perW j) (opening d J V T) t x =
      wordAt (perW i) (primary d T) (reduceTime J t) (redT d x) := by
  apply Option.some.inj
  have a := h.anchor (red_bx p.pos x)
  rw [← before_word (T:=opening d J V T) (chron_so _) (h.forward p g),← before_word (T:=primary d T) (chron_so _) h.closed,
    p.list g hx,← perW_red j x]
  exact a.word (fun _ e => g.times e) (g.standard.srt _) p.hJ ht

end Indexed

theorem restore_index (p : Place d J V) (g : Regular d J T)
    (r : run (opening d J V T) (perW j) = some (perW j)) :
    ∃! i, Indexed d J V T i j := by
  have loc (x : Site) : ∃ init,
      Anchored (TV (primary d T) x) (reduceTime J V.t0) init (perW j x) := by
    by_cases hx : x ∈ sites d
    · obtain ⟨y,hy,rfl⟩ := p.rep hx
      have b := (run_iff _ _ _).mp r y
      rw [p.list g hy,← perW_red j y] at b
      exact spin_restore (g.standard.srt _) b
    · rw [primary_out p.pos hx]
      exact ⟨perW j x,rfl,rfl⟩
  choose w hw using loc
  let i := PA.res d w
  have closed : run (primary d T) (perW i) = some (perW i) := by
    refine (run_iff _ _ _).mpr (fun x => ?_)
    by_cases hx : x ∈ sites d
    · rw [show perW i x = w x from per_res _ hx]
      exact (hw x).loop
    rw [primary_out p.pos hx]
    rfl
  have k : Indexed d J V T i j := by
    refine ⟨closed,?_⟩
    unfold endIndex
    conv_rhs => rw [← PA.res_perW j]
    refine PA.res_eq.mpr fun x hx => Option.some.inj ?_
    rw [← before_word (T:=primary d T) (chron_so _) closed,show perW i x = w x from per_res _ hx]
    exact (hw x).start
  exact ⟨i,k,fun _ h => Indexed.unique g h k⟩

theorem opens_iff (p : Place d J V) (g : Regular d J T) (j : PA.KT d) :
    run (opening d J V T) (perW j) = some (perW j) ↔ ∃! i, Indexed d J V T i j :=
  ⟨restore_index p g,fun h => h.exists.choose_spec.forward p g⟩

#print axioms before_word
#print axioms Indexed.anchor
#print axioms Indexed.unique
#print axioms Indexed.forward
#print axioms Indexed.current
#print axioms restore_index
#print axioms opens_iff
end FH.P84A
