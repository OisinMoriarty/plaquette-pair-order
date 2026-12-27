/-
A distinct-site clock law lifts to a unique translated base event at every touched site.
-/
import FH.CY_GPeriodic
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

def translateTimed (d J : ℕ) (c : Copy) (a : Timed) : Timed :=
  ⟨a.t+c.2.2*J,(a.us.map (shU d c)).filter (fun u => decide (winS d u.x)),a.pin⟩

def column (d J : ℕ) (L : List Timed) (c : Copy) : List Timed :=
  if c.2.2 < -2 ∨ 2 < c.2.2 then [] else L.map (translateTimed d J c)

def spread (d J : ℕ) (L : List Timed) := (FHG.cps 3).flatMap (column d J L)

theorem GoodList.simple (h : GoodList d J L) (ha : A₀ ∈ L) (z : Site) :
    (A₀.us.filter fun u => decide (redT d u.x = z)).length ≤ 1 := by
  have hs := h.one z _ (show reduceTimed d A₀ ∈ reduced d L from List.mem_map_of_mem ha)
  simpa only [reduceTimed,List.filter_map,List.length_map,Function.comp_def,reduceUnit] using hs

theorem GoodList.inject (h : GoodList d J L) (ha : A₀ ∈ L)
    (hp : p₀ ∈ A₀.us) (hq : p₁ ∈ A₀.us) (he : redT d p₀.x = redT d p₁.x) : p₀ = p₁ := by
  have hs := h.simple ha (redT d p₁.x)
  have hp' : p₀ ∈ (A₀.us.filter fun u => decide (redT d u.x = redT d p₁.x)) :=
    List.mem_filter.mpr ⟨hp,decide_eq_true he⟩
  have hq' : p₁ ∈ (A₀.us.filter fun u => decide (redT d u.x = redT d p₁.x)) :=
    List.mem_filter.mpr ⟨hq,by simp⟩
  generalize A₀.us.filter _ = l at hp' hq' hs
  match l with
  | [] => contradiction
  | [x] => exact (List.mem_singleton.mp hp').trans (List.mem_singleton.mp hq').symm
  | _::_::_ => simp at hs

def Differs (d : ℕ) (z : Site) (a a' : Timed) :=
  (∃ u ∈ a.us, redT d u.x = z) → (∃ u ∈ a'.us, redT d u.x = z) → a.t ≠ a'.t

theorem GoodList.diff (h : GoodList d J L) (z : Site) : L.Pairwise (Differs d z) := by
  have hs := h.dst z
  rw [Dst,reduced,List.pairwise_map] at hs
  refine hs.imp fun {a b} hc ha hb => ?_
  obtain ⟨u,hu,he⟩ := ha
  obtain ⟨v,hv,hf⟩ := hb
  exact hc ⟨reduceUnit d u,List.mem_map_of_mem hu,he⟩ ⟨reduceUnit d v,List.mem_map_of_mem hv,hf⟩

theorem Differs.identical (h : L.Pairwise (Differs d z)) (ha : A₀ ∈ L) (hb : A₁ ∈ L)
    (hp : p₀ ∈ A₀.us) (hq : p₁ ∈ A₁.us) (he : redT d p₀.x = z)
    (hf : redT d p₁.x = z) (ht : A₀.t = A₁.t) : A₀ = A₁ := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨hd,hr⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl|ha
    · rcases List.mem_cons.mp hb with rfl|hb
      · rfl
      exact (hd _ hb ⟨_,hp,he⟩ ⟨_,hq,hf⟩ ht).elim
    rcases List.mem_cons.mp hb with hb'|hb'
    · rw [← hb'] at hd
      exact (hd _ ha ⟨_,hq,hf⟩ ⟨_,hp,he⟩ ht.symm).elim
    exact ih hr ha hb'

theorem reduced_at (h : (shU d c p₀).x = z) : redT d p₀.x = redT d z := by
  rw [← h];exact (site_red d c p₀.x).symm

theorem GoodList.same (h : GoodList d J L) (ha : A₀ ∈ L) (hb : A₁ ∈ L)
    (hp : p₀ ∈ A₀.us) (hq : p₁ ∈ A₁.us) (he : (shU d c p₀).x = z)
    (hf : (shU d c' p₁).x = z) (ht : A₀.t + c.2.2*J = A₁.t + c'.2.2*J)
    (hd : 0 < d) : c = c' := by
  have k : c.2.2 = c'.2.2 := by
    obtain ⟨h₀,h₁⟩ := h.time _ ha
    obtain ⟨h₂,h₃⟩ := h.time _ hb
    rcases lt_trichotomy c.2.2 c'.2.2 with lt|eq|gt
    · have : (c.2.2:ℝ) + 1 ≤ c'.2.2 := by exact_mod_cast lt
      nlinarith
    · exact eq
    have : (c'.2.2:ℝ) + 1 ≤ c.2.2 := by exact_mod_cast gt
    nlinarith
  rw [k,add_left_inj] at ht
  obtain rfl := Differs.identical (h.diff _) ha hb hp hq (reduced_at he) (reduced_at hf) ht
  obtain rfl := h.inject ha hp hq ((reduced_at he).trans (reduced_at hf).symm)
  have e : (shU d c p₀).x = (shU d c' p₀).x := he.trans hf.symm
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [shU,Prod.mk.injEq,add_right_inj,mul_left_inj' hd'] at e
  exact Prod.ext e.1 (Prod.ext e.2 k)

#print axioms GoodList.same
end FH.CY.GT
