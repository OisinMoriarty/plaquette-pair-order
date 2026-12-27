/-
First order version of E8_Diff. The two samples share the orientation.
-/
import FH.Y7_Schwarz
import FH.CN_OutB
import FH.PF_E2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17

section diff
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {g : ℝ} {i : ℕ}
variable {mG : MeasurableSpace (ML (pmC d J (Pm' D F q μ m) hor))} {ok : Finset (pmC d J (Pm' D F q μ m) hor).Cell → ML (pmC d J (Pm' D F q μ m) hor) → Prop}
local notation "𝐜" => cq cst F q
set_option maxHeartbeats 1200000 in
theorem fibre (hc : 𝐜.Ok) (hR : 1 ≤ q.R₀) (p0 : Pre5 mG ok agB 𝐜 q.R₀ i (stB D b cst F q μ m d J hor g i).1 (stB D b cst F q μ m d J hor g i).2)
    (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m d J hor g (i + 1)).1 (stB D b cst F q μ m d J hor g (i + 1)).2) {H : FH.C.Fld} (hh : ‖H‖ ≤ 𝐜.del q.R₀ (i + 1) / 2)
    {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) (Pr : HB d J → Prop) (M : Finset (MkB d J)) :
   
    let Δ := fun Z => valB D b cst F q μ m d J (i + 1) hor g Z T Pr M - valB D b cst F q μ m d J i hor g Z T Pr M
    |Δ H - Δ 0| ≤
      16 / 𝐜.del q.R₀ (i+1)^2 * ‖H‖ * (AB D b cst F q μ m d J hor g i T).toReal := by
  classical
  dsimp only
  unfold valB
  by_cases w : ∃ ω : HB d J, Pr ω
  swap
  · simp only [dif_neg w,sub_self,abs_zero]
    positivity
  simp only [dif_pos w]
  set ω := w.choose
  set U := (stB D b cst F q μ m d J hor g i).1
  set V := VB D b cst F q μ m d J hor g i
  let f := fun Z (a : V.ι) => if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Z).re else 0
  have split (Y : FH.C.Fld) (hy : ‖Y‖ ≤ 𝐜.del q.R₀ (i+1)) :
      (∑' a : (U.add V).ι, if hul (d := d) (J := J) ((U.add V).sup a) = T then ((U.add V).val a ω M Y).re else 0) -
      (∑' a : U.ι, if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0) = ∑' a, f Y a ∧ Summable (f Y) := by
    let f : (U.add V).ι → ℝ := fun a => if hul (d := d) (J := J) ((U.add V).sup a) = T then ((U.add V).val a ω M Y).re else 0
    have oldfin : ∑' a : U.ι, (if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun z _ => old_sum hc hR p0 z) (all_sum (P := pmC d J (Pm' D F q μ m) hor) (fun a => U.sup a) _)
    have d1 := FH.W.summable_of_dom (f := fun a : U.ι => if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0)
      (N := fun a => if (U.sup a).Nonempty then supN (𝐜.del q.R₀ (i + 1)) (U.val a) else 0) (fun a => by
        dsimp only
        by_cases h : hul (d := d) (J := J) (U.sup a) = T
        · rw [if_pos h, if_pos (hul_ne (h ▸ hT))]; exact FH.W.re_le_supN (P := pmC d J (Pm' D F q μ m) hor) hy ω M
        · rw [if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]; exact zero_le _) oldfin
    have d2 := FH.W.summable_of_dom (f := fun a : V.ι => if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0)
      (N := fun a => if hul (d := d) (J := J) (V.sup a) = T then NB D b cst F q μ m d J hor g i a else 0) (fun a => by
        dsimp only
        by_cases h : hul (d := d) (J := J) (V.sup a) = T
        · rw [if_pos h, if_pos h]; exact FH.W.re_le_supN (P := pmC d J (Pm' D F q μ m) hor) hy ω M
        · rw [if_neg h, if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]) (AB_fin p1 hT)
    have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : V.ι, f (Sum.inr a) := Summable.tsum_sum (f := f) d1.1 d2.1
    refine ⟨?_,d2.1⟩
    show ∑' a, f a - _ = _
    rw [split]
    have e : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
    show ∑' a : U.ι, (if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0) + ∑' a : V.ι, (if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Y).re else 0) - _ = _
    rw [e]
  obtain ⟨p,sp⟩ := split H (by linarith [norm_nonneg H])
  obtain ⟨z,sz⟩ := split 0 (by rw [norm_zero]; linarith [norm_nonneg H])
  erw [p,z]
  rw [← sp.tsum_sub sz]
  let B := 16 / 𝐜.del q.R₀ (i+1)^2 * ‖H‖
  let N := fun a : V.ι => if hul (d:=d) (J:=J) (V.sup a) = T then NB D b cst F q μ m d J hor g i a else 0
  have fin : ∑' a, er B * N a ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (AB_fin p1 hT)
  have term : ∀ a, er |f H a - f 0 a| ≤ er B * N a := by
    intro a
    dsimp only [f,N]
    by_cases ha : hul (d:=d) (J:=J) (V.sup a) = T
    · simp only [if_pos ha]
      have hp : PotOkC agB 𝐜 q.R₀ (i+1) (U.add V) := p1.pot
      have e := val_le hc hR hp (Sum.inr a) ω M hh
      refine le_trans ?_ e
      apply ENNReal.ofReal_le_ofReal
      change |(V.val a ω M H).re - (V.val a ω M 0).re| ≤ ‖V.val a ω M H - V.val a ω M 0‖
      rw [← Complex.sub_re];exact Complex.abs_re_le_norm _
    · simp [ha,er]
  have e := (FH.W.summable_of_dom term fin).2
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ B by unfold B; positivity)] at e
  exact e
end diff
end FH.Y7
#print axioms FH.Y7.fibre
