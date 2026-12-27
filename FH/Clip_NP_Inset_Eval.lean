/-
The original valB sums are bounded using the retained model. Their
choice of representative has not been changed. Each term can use its
own matching retained representative, even for a malformed shown word.
-/
import FH.Clip_NP_Inset_Mass
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

variable {hor : Bool}
open FH.HI

theorem point_pay {M : PM} {U : Pot M} {S : Set M.Hist}
    {A : Finset M.Cell → M.Hist → M.Hist → Prop} (hu : ULocal S A U)
    (a : U.ι) (ω ν : M.Hist) (hn : ν ∈ S) (ha : A (U.sup a) ω ν)
    {δ : ℝ} {y : Fld} (hy : ‖y‖ ≤ δ) (G : ML M) :
    er |(U.val a ω G y).re| ≤ supN δ ((pot S U).val a) := by
  rw [hu a ω ν hn ha]
  exact FH.W.re_le_supN (P:=Part.keep M S) (f:=(pot S U).val a) hy ⟨ν,hn⟩ G

theorem pay {X : Finset Cell} (hx : fits d J X) {w : History} {ω : HB d J}
    (np : ¬ (s.g = 0 ∧ pinIn (shiftCells (sA d X) (sT J X) X) w))
    (hw : Shw (shiftCells (sA d X) (sT J X) X) w ω)
    {U : Pot (s.M d J hor)} (hu : ULocal (chosen s.g d J) agB U)
    (a : U.ι) (he : hul (d:=d) (J:=J) (U.sup a) = img d J X)
    {y : Fld} (hy : ‖y‖ ≤ disc s k) (G : Finset (MkB d J)) :
    er |(U.val a ω G y).re| ≤ supN (disc s k) ((pot (chosen s.g d J) U).val a) := by
  obtain ⟨ν,hn,ha⟩ := General.witness_at hx np hw he
  exact point_pay hu a ω ν hn ha hy G

theorem valB_diff (hv : s.Valid) (hp : s.Period (k+1) d J)
    (prev : ∀ j < k + 1, General.Good s j)
    {Y : Fld} (hy : ‖Y‖ ≤ disc s k) {X : Finset Cell} (hx : fits d J X) (w : History)
    (np : ¬ (s.g = 0 ∧ pinIn (shiftCells (sA d X) (sT J X) X) w))
    (M : Finset (MkB d J)) :
    let T := img d J X
    let Pr := Shw (shiftCells (sA d X) (sT J X) X) w
    |FH.R6.valB s.D s.b s.cst s.F s.q s.μ s.m d J (k+1) hor s.g Y T Pr M -
      FH.R6.valB s.D s.b s.cst s.F s.q s.μ s.m d J k hor s.g Y T Pr M| ≤
        (budget s d J hor k T).toReal := by
  intro T Pr
  have hT : T.Nonempty := (hx.1.image _).image _
  have h := hp.lower hv (Nat.le_succ k)
  have p := fun j (hj : j < k) => prev j (by omega)
  have p0 := prior hv h hor false p
  have p1 := prior hv hp hor false prev
  unfold FH.R6.valB
  by_cases e : ∃ ω : HB d J, Pr ω
  swap
  · rw [dif_neg e,dif_neg e,sub_self,abs_zero]
    exact ENNReal.toReal_nonneg
  rw [dif_pos e,dif_pos e]
  let ω := e.choose
  let U := (s.S d J hor k).1
  let W := V s d J hor k
  let I := pot (chosen s.g d J) U
  let f : (U.add W).ι → ℝ := fun a =>
    if hul (d:=d) (J:=J) ((U.add W).sup a) = T then ((U.add W).val a ω M Y).re else 0
  have oldfin : ∑' a : U.ι, (if (U.sup a).Nonempty then supN (disc s k) (I.val a) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun z _ =>
      old_sum (thin_ok hv.hc hv.hA) hv.h1 (fun a => (p0.pot a).1) p0.c17 z)
        (all_sum (P:=Part.keep (s.M d J hor) (chosen s.g d J)) (fun a => U.sup a) _)
  have d1 := FH.W.summable_of_dom
    (f:=fun a : U.ι => if hul (d:=d) (J:=J) (U.sup a) = T then (U.val a ω M Y).re else 0)
    (N:=fun a => if (U.sup a).Nonempty then supN (disc s k) (I.val a) else 0) (fun a => by
      dsimp only
      by_cases z : hul (d:=d) (J:=J) (U.sup a) = T
      · rw [if_pos z,if_pos (hul_ne (z ▸ hT))]
        exact pay hx np e.choose_spec (U:=U) (all hv h hor false p).1 a z hy M
      · rw [if_neg z,abs_zero,show er 0 = 0 from ENNReal.ofReal_zero]
        exact zero_le _) oldfin
  have hw : ULocal (chosen s.g d J) agB W := fun a => (all hv hp hor false prev).1 (Sum.inr a)
  have d2 := FH.W.summable_of_dom
    (f:=fun a : W.ι => if hul (d:=d) (J:=J) (W.sup a) = T then (W.val a ω M Y).re else 0)
    (N:=fun a => if hul (d:=d) (J:=J) (W.sup a) = T then cost s d J hor k a else 0)
    (fun a => by
      dsimp only
      by_cases z : hul (d:=d) (J:=J) (W.sup a) = T
      · rw [if_pos z,if_pos z]
        exact pay hx np e.choose_spec hw a z hy M
      · rw [if_neg z,if_neg z,abs_zero,show er 0 = 0 from ENNReal.ofReal_zero]) (finite p1 hT)
  have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : W.ι, f (Sum.inr a) :=
    Summable.tsum_sum (f:=f) d1.1 d2.1
  show |∑' a, f a - ∑' a : U.ι, f (Sum.inl a)| ≤ _
  rw [split,add_sub_cancel_left]
  exact d2.2

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.valB_diff
