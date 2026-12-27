/-
FH.S8_Join0. A zero-crossing specialization of glueG, with
the boundary charge paid from the area budget.
-/
import FH.S8_Flow
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.HX.Sh FH.HX.Cu FH.QG FH.BR

structure Sized (s : ℝ) (Q : Box) : Prop where
  lo : 1 ≤ Q.len
  hi : Q.len ≤ 2*s
  x : (Q.L1:ℝ) ≤ 2*s
  y : (Q.L2:ℝ) ≤ 2*s

variable {ι : Type} [Fintype ι] {Q D : Box} {B : ι → Box}
    {L : List Action} {u v w : Word} {S : State} {s t g M : ℝ} {e : Ext}

theorem Sized.border (h : Sized s Q) : ((bdC Q).card:ℝ) ≤ 72*s^2 := by
  apply (bdC_card h.lo).trans
  have s0 : 0 ≤ s := by linarith [h.lo,h.hi]
  have xy := mul_le_mul h.x h.y (Nat.cast_nonneg _) (by positivity)
  have z := mul_le_mul (add_le_add h.x h.y) h.hi Q.hlen.le (by positivity)
  unfold FH.B.bArea;linarith

theorem lower_mono {x y : ℝ} {z : ℝ≥0∞} (le : x ≤ y) (h : lower y z) : lower x z :=
  (EReal.coe_le_coe_iff.mpr le).trans h

theorem join0 (h : Two Finset.univ B Q t) (hg : 0 ≤ g) (r : Regular S M)
    (c : Clean Q t L) (he : e.ok Q ⟨u,v,L⟩) (size : ∀ i, Sized s (B i))
    {x : ι → ℝ} (hx : ∀ i, lower (x i) (Zg S g .open_ (B i) (rP B Q ⟨u,v,L⟩ w [] i))) :
    lower (∑ i, x i - (Fintype.card ι:ℝ)*144*s^2) (Zg S g e Q ⟨u,v,L⟩) := by
  classical
  let e1 : Fin 0 → FreeEvent := Fin.elim0
  let Sl : Set (Fin 0 → ℝ) := Set.univ
  have z : volume Sl = 1 := by rw [volume_pi,Measure.pi_univ];simp
  have k := glueG (wm:=w) (Sl:=Sl) (A:=1) hg h r.pot r.meas r.supp (lam:=⟨u,v,L⟩)
    c he e1 (fun i => Fin.elim0 i) MeasurableSet.univ
    (fun _ _ => ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩) zero_le_one (fun i => Fin.elim0 i)
    x (by intro y _ i _;simpa only [lst,List.ofFn_zero] using hx i)
  rw [z,mul_one,pow_zero,ENNReal.ofReal_one,mul_one,← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add] at k
  apply lower_mono _ (lower_of k)
  have b : ((∑ i,(bdC (B i)).card:ℕ):ℝ) ≤ Fintype.card ι*(72*s^2) := by
    rw [Nat.cast_sum]
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (size i).border))
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (∑ i,(bdC (B i)).card)) r.small]

variable [Nonempty ι]

theorem Rows.join (h : Rows Q D B) (hg : 0 ≤ g) (r : Regular S M)
    (c : Clean Q D.t1 L) (he : e.ok Q ⟨u,v,L⟩) (sd : Sized s D) (sz : ∀ i, Sized s (B i))
    {a : ℝ} {x : ι → ℝ} (ha : lower a (Zg S g .open_ D (slice D L u w)))
    (hx : ∀ i, lower (x i) (Zg S g .open_ (B i) (slice (B i) L w v))) :
    lower (a + ∑ i, x i - (Fintype.card ι+1:ℝ)*144*s^2) (Zg S g e Q ⟨u,v,L⟩) := by
  have b := join0 (x:=pair a x) (w:=w) h.two hg r c he
    (s:=s) (by rintro (_|i);exact sd;exact sz i)
    (by rintro (_|i);rw [h.rlow];exact ha;rw [h.rhigh];exact hx i)
  simpa only [Fintype.sum_option,pair,Fintype.card_option,Nat.cast_add,Nat.cast_one] using b

#print axioms Rows.join
end FH.S8
