/-
Transposition of two finite lists under concatenation, and recovery of the encoded free list.
-/
import FH.CY_GHalves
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

theorem distribute {A B : Type} (l : List A) (f g : A → List B) :
    ((l.flatMap f) ++ l.flatMap g).Perm (l.flatMap fun i => f i ++ g i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact (List.Perm.append_right _ List.perm_append_comm).trans
      (by rw [List.append_assoc];exact List.Perm.append_left _ ih)

theorem transpose {A B C : Type} (l : List A) (r : List B) (f : A → B → List C) :
    (l.flatMap fun i => r.flatMap (f i)).Perm (r.flatMap fun j => l.flatMap fun i => f i j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.append_left _ ih).trans (distribute r _ _)

theorem decode (Q : Box) (l : List (ℝ × FreeEvent)) :
    FHG.halves Q ⟨l.length,fun i => (l.get i).1,fun i => (l.get i).2⟩ =
      l.flatMap fun p => FH.RiskH.Tests.ordinary Q p.1 p.2 := by
  rw [ord_halves]
  conv_rhs => rw [← List.ofFn_get l,List.ofFn_eq_map,List.flatMap_map]

omit [NeZero d] [NeZero J] in
theorem expand (Q : Box) (w : PA.KT d) (Γ : FHG.Graph) (ts : Fin n → ℝ) (ev : Fin n → EvT d) :
    FHG.halves Q (trial d J w Γ ts ev).liftFl =
      keys.flatMap fun c => (List.finRange n).flatMap fun i => visible Q d J (ts i) (ev i).1 c := by
  unfold FHG.THist.liftFl
  rw [decode,List.flatMap_assoc]
  apply List.flatMap_congr
  intro c _
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  change Fin n at i
  dsimp only [trial]
  cases (ev i).1 <;> rfl

#print axioms expand
end FH.CY.GT
