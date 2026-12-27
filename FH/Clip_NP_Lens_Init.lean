/-
An eventual coupling of the real conditional model at a fixed trial.
-/
import FH.Clip_NP_Lens_Outer
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool} {g : ℝ}
  {a : Ret g d J} {b : ℕ → Ret g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)} {n : ℕ}
local notation "Co" => model g d J P hor
local notation "Ag" => Part.agrees (pmC d J P hor) (chosen g d J) agB


variable (P g hor)
theorem mass {V : CbB d J} (G : Finset (MkB d J))
    (h : Clear J V.1 (Tail Y)) (hx : cls' V.1 ⊆ X) (H : Approx X Y a b) :
    ∀ᶠ m in atTop, SameMass Co g V ((Co).ext V a G) ((Co).ext V (b m) G) := by
  refine ((later h).and H).mono ?_
  intro m hm W hW
  have e0 : (μ P g V.1 W (extC V.1 a.1.1 G)).map (draw V.1 W (extC V.1 a.1.1 G) a) =
      cond P g V.1 W G a :=
    map_draw _ _ _ (Rok_ext _ a.1 _) (Fine.ext a.2 _ _)
  have e1 : (μ P g V.1 W (extC V.1 a.1.1 G)).map (draw V.1 W (extC V.1 (b m).1.1 G) a) =
      cond P g V.1 W G (b m) :=
    redraw (a:=a) (a':=b m) P g (cb_len V) hm.1 (G:=W) hW hx hm.2 G G a
  change cond P g V.1 W G (b m) Set.univ = cond P g V.1 W G a Set.univ
  rw [← e0,← e1, Measure.map_apply (draw_m _ _ _ _) MeasurableSet.univ,
    Measure.map_apply (draw_m _ _ _ _) MeasurableSet.univ,Set.preimage_univ,Set.preimage_univ]

theorem flags {q : Tr Co n}
    (h : ∀ l, Clear J (q.2 l).1 (Tail Y)) (hx : ∀ l, (Co).cells (q.2 l) ⊆ X)
    (H : Approx X Y a b) (W : Finset (MkB d J)) :
    ∀ᶠ m in atTop, ∀ l, (Co).I g (q.2 l) a W = (Co).I g (q.2 l) (b m) W := by
  refine Filter.eventually_all.mpr fun l => ((later (h l)).and H).mono fun m hm => ?_
  exact flag P g hor _ hm.1 (hx l) hm.2 W

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.mass
#print axioms FH.RiskH.NP.Lens.flags
