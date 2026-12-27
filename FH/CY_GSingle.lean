/-
Every nonempty time-wall contribution from the torus is represented by a touched free move.
-/
import FH.CY_GTouch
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

omit [NeZero J] in
theorem has_address {x y : Site} (h : tp d x = tp d y) (k : ℤ) :
    ∃ c : Copy, c.2.2 = k ∧ atSite d c x = y := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := FH.R4.red_iff.mp (tp_red.mp h)
  refine ⟨(a,b,k),rfl,?_⟩
  simp only [atSite,Prod.ext_iff]
  constructor <;> linarith

omit [NeZero d] [NeZero J] in
theorem at_nbr (d : ℕ) (c : Copy) (x : Site) (b : Bool) :
    atSite d c (nbr x b) = nbr (atSite d c x) b := by
  cases b <;> simp [atSite,nbr] <;> ring

omit [NeZero J] in
theorem reaches (Q : Box) (A : ℝ × Ac d) (h : slip Q J A ≠ []) :
    inT Q J A.1 ∧ ∃ u ∈ uo A.2, inS Q u.1 ∧ ¬ inA Q J A := by
  unfold slip outsidePart at h
  split_ifs at h with ha ht
  all_goals try contradiction
  refine ⟨ht.1,?_⟩
  by_contra! hn
  apply h
  refine List.flatMap_eq_nil_iff.mpr fun u hu => List.flatMap_eq_nil_iff.mpr fun v hv => ?_
  obtain ⟨hv,hv'⟩ := List.mem_filter.mp hv
  have hs := (inS_iff _ _).mpr ⟨v,Finset.mem_toList.mp hv,of_decide_eq_true hv'⟩
  exact (ha (hn u hu hs)).elim

omit [NeZero J] in
theorem no_pin (Q : Box) {e : EvT d} (he : e.1 = .pin q₀ α α') :
    slip Q J (t,Sum.inl e) = [] := by
  by_contra hn
  obtain ⟨ht,u,hu,hs,ha⟩ := reaches _ _ hn
  apply ha
  refine ⟨ht,fun v hv => ?_⟩
  simp only [uo,he,FreeEvent.units,List.map_cons,List.map_nil,List.mem_singleton] at hu hv
  rwa [hv,← hu]

theorem reach_touch {e : EvT d} (he : e.1 = .move q₀ b α β α' β')
    (hp : Periodic d J z δ)
    (h : slip (shift z δ Q) J (t,Sum.inl e) ≠ []) : ∃ c, Touch Q d J q₀ b t c := by
  obtain ⟨ht,u,hu,hs,_⟩ := reaches _ _ h
  change inT (shift z δ Q) J t at ht
  rw [hp.arc,inT_ex] at ht
  obtain ⟨k,hk⟩ := ht
  rw [mul_comm] at hk
  obtain ⟨y,hy,heq⟩ := (inS_iff _ _).mp hs
  rw [FH.RiskH.Translate.sites] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  rw [hp.spatial] at heq
  simp only [uo,he,FreeEvent.units,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl|rfl
  · obtain ⟨c,hc,hx'⟩ := has_address heq.symm k
    exact ⟨c,by rwa [hc],Or.inl (hx'.symm ▸ hx)⟩
  obtain ⟨c,hc,hx'⟩ := has_address heq.symm k
  rw [at_nbr] at hx'
  exact ⟨c,by rwa [hc],Or.inr (hx'.symm ▸ hx)⟩

#print axioms reach_touch
end FH.CY.GT
