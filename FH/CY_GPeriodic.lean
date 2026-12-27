/-
Conditions on the unwrapped list valid for arbitrary physical prescribed moves and all canonical completions.
-/
import FH.CY_GLists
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

open FHG (winS shU liftH)
open FH.R4 (En UV Nice shE)
variable {A₀ A₁ : Timed} {p₀ p₁ : Unit1}

def reduceUnit (d : ℕ) (u : Unit1) : Unit1 := ⟨redT d u.x,u.a,u.a'⟩
def reduceTimed (d : ℕ) (a : Timed) : Timed := ⟨a.t,a.us.map (reduceUnit d),a.pin⟩
def reduced (d : ℕ) (L : List Timed) := L.map (reduceTimed d)
def Bounded (d : ℕ) (L : List Timed) :=
  ∀ a ∈ L, ∀ u ∈ a.us, (0 ≤ u.x.1 ∧ u.x.1 ≤ d) ∧ (0 ≤ u.x.2 ∧ u.x.2 ≤ d)
structure GoodList (d J : ℕ) (L : List Timed) : Prop where
  time : ∀ a ∈ L, 0 < a.t ∧ a.t < J
  rng : Bounded d L
  one : ∀ z, One (reduced d L) z
  dst : ∀ z, Dst (reduced d L) z

omit [NeZero d] [NeZero J] in
theorem pres_bx (hg : FHG.GraphOkT d J Γ) (ha : A₀ ∈ prescribed Γ)
    (hu : p₀ ∈ A₀.us) : p₀.x ∈ (tbox d 1).sites := by
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp ha
  have hr := (hg.dom i).1
  generalize Γ.node i = v at he hr
  cases v with
  | station => simp_all [FHG.Node.timed?]
  | phys =>
    simp [FHG.Node.timed?] at he
    subst A₀
    simp only [List.mem_singleton] at hu
    subst p₀
    exact hr

omit [NeZero d] [NeZero J] in
theorem trial_bounds (hg : FHG.GraphOkT d J Γ) :
    Bounded d (trial d J w Γ ts ev).base := by
  intro a ha u hu
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_dom.mp (pres_bx hg ha hu)
    exact ⟨⟨h₁,h₂.le⟩,h₃,h₄.le⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact FH.R4.ok_rng (evo_mem.mp (ev i).2) hu

omit [NeZero d] [NeZero J] in
theorem trial_reduced (hg : FHG.GraphOkT d J Γ) :
    reduced d (trial d J w Γ ts ev).base = raw Γ ts ev := by
  dsimp only [FHG.THist.base,reduced,raw]
  rw [List.map_append,List.map_ofFn]
  refine congrArg₂ List.append ?_ rfl
  exact List.map_congr_left (g:=id) (l:=prescribed Γ) (fun a ha => by
    have he : a.us.map (reduceUnit d) = a.us := List.map_congr_left (g:=id) (fun u hu => by
      simp only [reduceUnit,FH.R4.bx_red (pres_bx hg ha hu),id_eq]) |>.trans (List.map_id _)
    simp only [reduceTimed,he,id_eq])
    |>.trans (List.map_id _)

omit [NeZero J] in
theorem Reads.good (h : Reads ω (reduced d L)) (hd : 2 ≤ d) (k : Can J ω)
    (hb : Bounded d L) : GoodList d J L := by
  refine ⟨?_,hb,h.one hd k,h.dst k⟩
  intro a ha
  obtain ⟨i,he⟩ := h.index (show reduceTimed d a ∈ reduced d L from List.mem_map_of_mem ha)
  have ht := congrArg Timed.t he
  change ω.2 i = a.t at ht
  rw [← ht]
  exact k.tm i

#print axioms Reads.good
end FH.CY.GT
