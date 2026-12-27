/-
The complete repeated word remains simple at each individual site, even with equal times elsewhere.
-/
import FH.CY_GSpread
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ : V3} {v : Cv8} {u r : ℝ}

open FHG (Node pt shNode anchorG liftWindow)
open FHG.Anchor (Inner Copy Index keys ix label)
variable {Q : Box}

open FH.HX.Sh
variable {V : CbB d J} {δ : ℤ} {c c' : Copy} {q₀ : Site} {b : Bool}
  {α β α' β' : Letter} {e : FreeEvent}

attribute [local irreducible] FHG.cps
omit [NeZero d] [NeZero J]

open FHG (winS shU liftH)
open FH.R4 (En UV Nice shE)
variable {A₀ A₁ : Timed} {p₀ p₁ : Unit1}

theorem mem_column : A₀ ∈ column d J L c ↔
    (-2 ≤ c.2.2 ∧ c.2.2 ≤ 2) ∧ ∃ a ∈ L, translateTimed d J c a = A₀ := by
  rw [column]
  split
  · simp only [List.not_mem_nil,false_iff];omega
  · rw [List.mem_map,and_iff_right (by omega)]

theorem mem_spread : A₀ ∈ spread d J L ↔ ∃ c ∈ FHG.cps 3,
    (-2 ≤ c.2.2 ∧ c.2.2 ≤ 2) ∧ ∃ a ∈ L, translateTimed d J c a = A₀ := by
  simp only [spread,List.mem_flatMap,mem_column]

theorem unit_site (h : p₀ ∈ (translateTimed d J c A₀).us) (hx : p₀.x = z) :
    winS d z ∧ ∃ u ∈ A₀.us, (shU d c u).x = z ∧ shU d c u = p₀ := by
  obtain ⟨hu,hw⟩ := List.mem_filter.mp h
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hu
  exact ⟨hx ▸ of_decide_eq_true hw,v,hv,by rw [he,hx],he⟩

theorem GoodList.one_spread (h : GoodList d J L) (z : Site) : One (spread d J L) z := by
  intro a ha
  obtain ⟨c,_,_,a,hA,rfl⟩ := mem_spread.mp ha
  dsimp only [translateTimed]
  rw [List.filter_filter,List.filter_map,List.length_map]
  refine le_trans (List.Sublist.length_le ?_) (h.simple hA (redT d z))
  apply List.monotone_filter_right
  intro u hu
  simp only [Function.comp_def,Bool.and_eq_true,decide_eq_true_eq] at hu ⊢
  exact reduced_at hu.1

theorem GoodList.dst_spread (h : GoodList d J L) (hd : 0 < d) (z : Site) :
    Dst (spread d J L) z := by
  unfold Dst spread
  rw [List.pairwise_flatMap]
  constructor
  · intro c _
    unfold column
    split
    · exact List.Pairwise.nil
    rw [List.pairwise_map]
    refine (h.diff (redT d z)).imp fun {a b} he ha hb ht => ?_
    obtain ⟨u,hu,hx⟩ := ha
    obtain ⟨v,hv,hy⟩ := hb
    obtain ⟨_,u,hu,hx,_⟩ := unit_site hu hx
    obtain ⟨_,v,hv,hy,_⟩ := unit_site hv hy
    exact he ⟨_,hu,reduced_at hx⟩ ⟨_,hv,reduced_at hy⟩ (add_right_cancel ht)
  refine FH.R4.cps_nodup.imp fun {c c'} hc a ha b hb ha' hb' ht => hc ?_
  obtain ⟨_,a,hA,rfl⟩ := mem_column.mp ha
  obtain ⟨_,b,hB,rfl⟩ := mem_column.mp hb
  obtain ⟨u,hu,hx⟩ := ha'
  obtain ⟨v,hv,hy⟩ := hb'
  obtain ⟨_,u,hu,hx,_⟩ := unit_site hu hx
  obtain ⟨_,v,hv,hy,_⟩ := unit_site hv hy
  exact h.same hA hB hu hv hx hy ht hd

theorem GoodList.sort_spread (h : GoodList d J L) (hd : 0 < d) (z : Site) :
    Srt (TV (chron (spread d J L)) z) :=
  FH.R4.srt_chron (h.one_spread z) (h.dst_spread hd z)

#print axioms GoodList.sort_spread
end FH.CY.GT
