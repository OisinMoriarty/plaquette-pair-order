/-
Every in-window site sees exactly five complete copies of its reduced torus track.
-/
import FH.CY_GDistinct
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

def laps : List ℤ := [-2,-1,0,1,2]
def passes (J : ℕ) (l : List En) := laps.flatMap fun k => l.map (shE J k)

theorem mem_laps {k : ℤ} : k ∈ laps ↔ -2 ≤ k ∧ k ≤ 2 := by
  simp [laps];omega

theorem make_address (hd : 0 < d) (hx : winS d z)
    (hs : (0 ≤ p₀.x.1 ∧ p₀.x.1 ≤ d) ∧ (0 ≤ p₀.x.2 ∧ p₀.x.2 ≤ d))
    (hr : redT d p₀.x = redT d z) {k : ℤ} (hk : k ∈ laps) :
    ∃ c ∈ FHG.cps 3, c.2.2 = k ∧ (shU d c p₀).x = z := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := FH.R4.red_iff.mp hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  have hn : (0:ℤ) < d := by exact_mod_cast hd
  have h (m : ℤ) (hm : -3*(d:ℤ) ≤ d*m) (hm' : (d:ℤ)*m < 3*d) :
      -3 ≤ m ∧ m ≤ 3 := ⟨by nlinarith,by nlinarith⟩
  refine ⟨(a,b,k),?_,rfl,Prod.ext (by simp only [shU];linarith) (by simp only [shU];linarith)⟩
  rw [FH.R4.mem_cps (by norm_num)]
  obtain ⟨⟨x₁,x₂⟩,y₁,y₂⟩ := hs
  have := mem_laps.mp hk
  exact ⟨h _ (by dsimp only;linarith) (by dsimp only;linarith),
    h _ (by dsimp only;linarith) (by dsimp only;linarith),by dsimp only;omega⟩

theorem mem_reduced {p : En} :
    p ∈ TV (chron (reduced d L)) z ↔
      ∃ a ∈ L, ∃ u ∈ a.us, redT d u.x = z ∧ p = (a.t,u.a,u.a',a.pin) := by
  rw [FH.R4.mem_TV_chron,FH.R4.mem_TV]
  constructor
  · rintro ⟨a,ha,u,hu,hx,rfl⟩
    obtain ⟨a,hA,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,hA,v,hv,hx,rfl⟩
  rintro ⟨a,ha,u,hu,hx,rfl⟩
  exact ⟨reduceTimed d a,List.mem_map_of_mem ha,reduceUnit d u,List.mem_map_of_mem hu,hx,rfl⟩

theorem GoodList.mem (h : GoodList d J L) (hd : 0 < d) (z : Site) (p : En) :
    p ∈ TV (chron (spread d J L)) z ↔ winS d z ∧
      p ∈ passes J (TV (chron (reduced d L)) (redT d z)) := by
  rw [FH.R4.mem_TV_chron,FH.R4.mem_TV,passes,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,u,hu,hx,rfl⟩
    obtain ⟨c,_,hk,b,hb,rfl⟩ := mem_spread.mp ha
    obtain ⟨hw,v,hv,hv',rfl⟩ := unit_site hu hx
    exact ⟨hw,c.2.2,mem_laps.mpr hk,List.mem_map.mpr
      ⟨(b.t,v.a,v.a',b.pin),mem_reduced.mpr ⟨b,hb,v,hv,reduced_at hv',rfl⟩,rfl⟩⟩
  rintro ⟨hw,k,hk,hp⟩
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  obtain ⟨a,ha,u,hu,hx,rfl⟩ := mem_reduced.mp hp'
  obtain ⟨c,hc,rfl,he⟩ := make_address hd hw (h.rng _ ha _ hu) hx hk
  exact ⟨_,mem_spread.mpr ⟨c,hc,mem_laps.mp hk,a,ha,rfl⟩,shU d c u,
    List.mem_filter.mpr ⟨List.mem_map_of_mem hu,by simpa only [he,decide_eq_true_eq] using hw⟩,
    he,rfl⟩

#print axioms GoodList.mem
end FH.CY.GT
