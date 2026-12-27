/-
Lift a pole or physical atom to the nearest sheet of the parent. The
spatial lift is independent of time, and the temporal lift is independent
of the site, including at period zero.
-/
import FH.Wire_Split
import FH.Trials_Bridge
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

def base (x : Pl d) : Site := (x.1.val,x.2.val)
def rawPoint (x : Pl d) (t : ℝ) : V3 := (x.1.val,x.2.val,t)
def up (Q : Box) (x : Pl d) := base x - offs Q d (rawPoint x 0)
def tick (Q : Box) (j : Fin J) : ℤ := (j:ℕ) - offt Q J (0,0,(j:ℕ))

omit [NeZero d] [NeZero J] in
theorem up_eq (Q : Box) (x : Pl d) (J : ℕ) (t : ℝ) :
    ((↑(up Q x).1 : ℝ),(↑(up Q x).2 : ℝ),locClock Q J t) =
      center Q d J (rawPoint x t) := by
  ext <;> simp only [up,base,offs,stride,center,rlc,mid,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,rawPoint,locClock,cdf]
  all_goals push_cast;ring

omit [NeZero J] in
theorem up_tp (Q : Box) (x : Pl d) : tp d (up Q x) = x := by
  have he := (chart_per (d:=d) (J:=1) Q (rawPoint x 0)).spatial (up Q x)
  rw [← he,up,sub_add_cancel]
  exact tp_val _

omit [NeZero J] in
theorem tick_eq (Q : Box) (j : Fin J) : (tick Q j : ℝ) = locClock Q J (j:ℕ) := by
  simp only [tick,offt,mid,stride,locClock,cdf]
  push_cast
  ring

def lift (Q : Box) : MkB d J → FHG.Node
  | .ps x j => .station (up Q x) (tick Q j)
  | .un x t a b s => .phys (up Q x) (locClock Q J t.1) a b s none
  | .ed .. => .station 0 0

omit [NeZero d] [NeZero J] in
theorem up_un (Q : Box) (x : Pl d) (t : Time J) (a b : Letter) (s : ℤ) :
    FHG.pt (lift Q (MkB.un x t a b s)) = center Q d J (rawPoint x t.1) :=
  up_eq Q x J t.1

omit [NeZero d] [NeZero J] in
theorem up_ps (Q : Box) (x : Pl d) (j : Fin J) :
    FHG.pt (lift Q (MkB.ps x j)) = center Q d J (rawPoint x (j:ℕ)) := by
  change ((↑(up Q x).1 : ℝ),(↑(up Q x).2 : ℝ),(tick Q j : ℝ)) = _
  rw [tick_eq,up_eq]
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.up_ps

