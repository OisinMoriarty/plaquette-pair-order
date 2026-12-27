/- The D.16(ii) rectangular upper bound under an independently shifted
   field on one interior rectangle of a macroscopic cube. -/
import FH.J11_Integrate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
variable {ι : Type} {I : Finset ι} {Z : ι → Box} {U : Set ℝ} {i₀ : ι} {C : Finset Site}
open FH.HX.Cu.KQ (InB recP_str)


open FH.J9
variable {p p' E D r : ℝ}

lemma frame_price (hs : FH.KQ.Sup S Φ) (hb : FHG.n3 b ≤ 1)
    (hl : Unrestricted 16 Q lam) (g : Layout Q B r D)
    (outer : Quote S b r D p E) (inner : Quote S (b+h) r D p' E) :
    mgf S b h Q B lam ≤
      er (Real.exp (p*Q.vol + (p'-p)*B.vol + 27*E + seam S.P.τ*D^2)) := by
  obtain ⟨C,div,dc,hd,he,hw⟩ := g.partition
  let Z := Bx Q B 1
  let Y : Index → ℝ := fun i => p*(Z i).vol + E + (if i = center then (p'-p)*B.vol else 0)
  have eq : Z center = B := if_pos rfl
  have hq : ∀ i ∈ blocks, openSup S 16 (Z i) (field center b h i) ≤ (Y i : EReal) := by
    intro i hi
    by_cases e : i = center
    · subst i
      simp [field,Y]
      refine (inner _ (g.span _)).trans (EReal.coe_le_coe_iff.2 ?_)
      change _ * (Z center).vol + _ ≤ _
      rw [eq]; exact le_of_eq (by ring)
    · simp only [field,Y,if_neg e,add_zero]
      exact outer _ (g.span _)
  have bound := division div has_center hs hb hl dc hq
  have vol : ∑ i ∈ blocks, (Z i).vol = Q.vol := div.vol
  have sy : ∑ i ∈ blocks, Y i = p*Q.vol + (p'-p)*B.vol + 27*E := by
    simp only [Y,Finset.sum_add_distrib,← Finset.mul_sum,vol,
      Finset.sum_ite_eq',if_pos has_center,Finset.sum_const,nsmul_eq_mul,
      show blocks.card = 27 by decide]
    push_cast; ring
  rw [sy] at bound
  have hτ := S.P.hτ
  have x := (mul_le_of_le_one_right (Nat.cast_nonneg _) hs.2.small).trans hd
  have y := mul_le_mul_of_nonneg_left he hτ.le
  rw [show Q.t1 - Q.t0 = Q.len by unfold Box.t1; ring] at y
  change mgf _ _ _ _ (Z center) _ ≤ _ at bound
  rw [eq] at bound
  refine bound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have nn : 0 ≤ D^2 := sq_nonneg D
  unfold seam
  linarith only [x,y,hw,nn]

end FH.J11
#print axioms FH.J11.frame_price
