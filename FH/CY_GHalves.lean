/-
Exactly one visible copy contributes each ordinary free-event half, with its actual label and time.
-/
import FH.CY_GSingle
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

def atEvent (d : ℕ) (c : Copy) : FreeEvent → FreeEvent
  | .pin x a a' => .pin (atSite d c x) a a'
  | .move x b a w a' w' => .move (atSite d c x) b a w a' w'

def visible (Q : Box) (d J : ℕ) (t : ℝ) (e : FreeEvent) (c : Copy) :=
  ordinary Q (t+c.2.2*J) (atEvent d c e)

omit [NeZero d] [NeZero J] in
theorem any_visible (h : visible Q d J t (.move q₀ b α β α' β') c ≠ []) :
    Touch Q d J q₀ b t c := by
  unfold visible at h
  simp only [atEvent,FH.RiskH.Tests.ordinary] at h
  split at h
  · rename_i ht
    split at h
    · rename_i hx;exact ⟨ht,Or.inl hx.1⟩
    split at h
    · rename_i hy;exact ⟨ht,Or.inr hy.2⟩
    contradiction
  contradiction

theorem slip_touch {e : EvT d} (he : e.1 = .move q₀ b α β α' β')
    (hn : Nest V.1 Q) (hp : Periodic d J z δ)
    (ht : t ∈ Set.Ioo 0 (J:ℝ)) (h : Touch Q d J q₀ b t c) :
    slip (shift z δ Q) J (t,Sum.inl e) = (visible Q d J t e.1 c).map (move z δ) := by
  have ho := evo_mem.mp e.2
  rw [he,FHG.okT] at ho
  let e' : Ev0 V.1 := ⟨atEvent d c e.1,by
    rw [he];exact ⟨(h.foot hn).1,(h.foot hn).2,ho.2⟩⟩
  have hr : redE0 d e' = e := by
    apply Subtype.ext
    simp only [redE0,e',he,atEvent,redE,site_red,FH.R4.bx_red ho.1]
  have hs := slip_free hn hp e' ht
  rw [hr] at hs
  rw [visible,own_clock hn ht h.1]
  exact hs

theorem one_part {A B : Type} {f : A → List B} {l : List A} {x : A}
    (hu : l.Nodup) (hx : x ∈ l) (he : ∀ y ∈ l, f y ≠ [] → y = x) :
    l.flatMap f = f x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hx with rfl|hx
    · have hn : l.flatMap f = [] :=
        List.flatMap_eq_nil_iff.mpr fun y hy => by
          by_contra ne
          obtain rfl := he y (List.mem_cons_of_mem _ hy) ne
          exact ha hy
      simp [hn]
    have hn : f a = [] := by
      by_contra ne
      obtain rfl := he a List.mem_cons_self ne
      exact ha hx
    rw [List.flatMap_cons,hn,List.nil_append]
    exact ih hl hx (fun y hy => he y (List.mem_cons_of_mem _ hy))

theorem all_halves (e : EvT d) (hn : Nest V.1 Q) (hp : Periodic d J z δ)
    (ht : t ∈ Set.Ioo 0 (J:ℝ)) (hw : Inner d J Q) :
    slip (shift z δ Q) J (t,Sum.inl e) =
      (keys.flatMap (visible Q d J t e.1)).map (move z δ) := by
  cases he : e.1 with
  | pin x α α' =>
    rw [no_pin _ he,List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl : ∀ c ∈ keys,
      visible Q d J t (.pin x α α') c = []),List.map_nil]
  | move x b α β α' β' =>
    by_cases h : ∃ c, Touch Q d J x b t c
    · obtain ⟨c,hc⟩ := h
      have ho := evo_mem.mp e.2
      rw [he,FHG.okT] at ho
      rw [one_part FHG.Anchor.nd2 (hc.mem hw ho.1 ht)
        (f:=visible Q d J t (.move x b α β α' β'))
        (fun i _ hi => (any_visible hi).unique hc hn ht),← he]
      exact slip_touch he hn hp ht hc
    rw [List.flatMap_eq_nil_iff.mpr (fun i _ => by_contra fun hi => h ⟨i,any_visible hi⟩ : ∀ c ∈ keys,
      visible Q d J t (.move x b α β α' β') c = []),List.map_nil]
    by_contra ne
    exact h (reach_touch he hp ne)

#print axioms all_halves
end FH.CY.GT
