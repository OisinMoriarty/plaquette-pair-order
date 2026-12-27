/-
Split out just the new contribution, with summability and domination
on any history for which each visible support admits a representative.
-/
import FH.Clip_NP_Track_Cost
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Track
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k i : ℕ} {hor : Bool}

open Inset (V ULocal)
variable {T : Finset (Pl d × Fin J)} {ω : HB d J} {Pr : HB d J → Prop}

def Visible (g : ℝ) (T : Finset (Pl d × Fin J)) (ω : HB d J) : Prop :=
  ∀ X : Finset (RC d J), hul X = T → ∃ ν : HB d J, General.Fine g ν.1 ∧ agB X ω ν

theorem show_on {g : ℝ} {X : Finset Cell} (hx : fits d J X) {w : History}
    (np : ¬ (g = 0 ∧ pinIn (shiftCells (sA d X) (sT J X) X) w))
    (hw : Shw (shiftCells (sA d X) (sT J X) X) w ω) :
    Visible g (img d J X) ω := fun _ => General.witness_at hx np hw

theorem pay (hw : Visible s.g T ω)
    {U : Pot (s.M d J hor)} (hu : ULocal (chosen s.g d J) agB U)
    (a : U.ι) (he : hul (d:=d) (J:=J) (U.sup a) = T)
    {y : Fld} (hy : ‖y‖ ≤ disc s k) (G : Finset (MkB d J)) :
    er |(U.val a ω G y).re| ≤ supN (disc s k) ((pot (chosen s.g d J) U).val a) := by
  obtain ⟨ν,hn,ha⟩ := hw _ he
  exact Inset.point_pay hu a ω ν hn ha hy G

def term (T : Finset (Pl d × Fin J)) (ω : HB d J) (M : Finset (MkB d J))
    (Y : Fld) (U : Pot (s.M d J hor)) (a : U.ι) : ℝ :=
  if hul (d:=d) (J:=J) (U.sup a) = T then (U.val a ω M Y).re else 0

theorem increment (r : Tower s d J hor k) (hT : T.Nonempty) (hw : Visible s.g T ω)
    {Y : Fld} (hy : ‖Y‖ ≤ disc s k) (M : Finset (MkB d J)) :
    let f := term (s:=s) (hor:=hor) T ω M Y
    let U := (s.S d J hor k).1
    let W := V s d J hor k
    (∑' a, f (U.add W) a) - (∑' a, f U a) = (∑' a, f W a) ∧
    Summable (f W) ∧ |∑' a, f W a| ≤ (budget s d J hor k T).toReal := by
  dsimp only
  have p0 := r.pre _ (Nat.le_succ _)
  have p1 := r.pre _ le_rfl
  let U := (s.S d J hor k).1
  let W := V s d J hor k
  let I := pot (chosen s.g d J) U
  let f : (U.add W).ι → ℝ := fun a =>
    if hul (d:=d) (J:=J) ((U.add W).sup a) = T then ((U.add W).val a ω M Y).re else 0
  have oldfin : ∑' a : U.ι, (if (U.sup a).Nonempty then supN (disc s k) (I.val a) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun z _ =>
      Inset.old_sum r.hc r.h1 (fun a => (p0.pot a).1) p0.c17 z)
        (all_sum (P:=Part.keep (s.M d J hor) (chosen s.g d J)) (fun a => U.sup a) _)
  have d1 := FH.W.summable_of_dom
    (f:=fun a : U.ι => if hul (d:=d) (J:=J) (U.sup a) = T then (U.val a ω M Y).re else 0)
    (N:=fun a => if (U.sup a).Nonempty then supN (disc s k) (I.val a) else 0) (fun a => by
      dsimp only
      by_cases z : hul (d:=d) (J:=J) (U.sup a) = T
      · rw [if_pos z,if_pos (hul_ne (z ▸ hT))]
        exact pay hw (U:=U) (r.view (Nat.le_succ _)).1 a z hy M
      · rw [if_neg z,abs_zero,show er 0 = 0 from ENNReal.ofReal_zero]
        exact zero_le _) oldfin
  have hw' : Inset.ULocal (chosen s.g d J) agB W := fun a => (r.view le_rfl).1 (Sum.inr a)
  have d2 := FH.W.summable_of_dom
    (f:=fun a : W.ι => if hul (d:=d) (J:=J) (W.sup a) = T then (W.val a ω M Y).re else 0)
    (N:=fun a => if hul (d:=d) (J:=J) (W.sup a) = T then cost s d J hor k a else 0)
    (fun a => by
      dsimp only
      by_cases z : hul (d:=d) (J:=J) (W.sup a) = T
      · rw [if_pos z,if_pos z]
        exact pay hw hw' a z hy M
      · rw [if_neg z,if_neg z,abs_zero,show er 0 = 0 from ENNReal.ofReal_zero]) (finite p1 hT)
  have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : W.ι, f (Sum.inr a) :=
    Summable.tsum_sum (f:=f) d1.1 d2.1
  refine ⟨?_,d2.1,d2.2⟩
  show (∑' a, f a) - (∑' a : U.ι, f (Sum.inl a)) = _
  rw [split,add_sub_cancel_left]
  rfl


theorem diff (r : Tower s d J hor k)
    {Y : Fld} (hy : ‖Y‖ ≤ disc s k) {X : Finset Cell} (hx : fits d J X) (w : History)
    (np : ¬ (s.g = 0 ∧ pinIn (shiftCells (sA d X) (sT J X) X) w))
    (M : Finset (MkB d J)) :
    let T := img d J X
    let Pr := Shw (shiftCells (sA d X) (sT J X) X) w
    |FH.R6.valB s.D s.b s.cst s.F s.q s.μ s.m d J (k+1) hor s.g Y T Pr M -
      FH.R6.valB s.D s.b s.cst s.F s.q s.μ s.m d J k hor s.g Y T Pr M| ≤
        (budget s d J hor k T).toReal := by
  intro T Pr
  unfold FH.R6.valB
  by_cases e : ∃ ω : HB d J, Pr ω
  · rw [dif_pos e,dif_pos e]
    obtain ⟨l,_,b⟩ := increment r ((hx.1.image _).image _) (show_on hx np e.choose_spec) hy M
    exact le_trans (congrArg abs l).le b
  rw [dif_neg e,dif_neg e,sub_self,abs_zero]
  exact ENNReal.toReal_nonneg

end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.diff
