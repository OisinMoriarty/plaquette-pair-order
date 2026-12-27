/-
FH.Fp21_Seat. An interior cube for all 0 < d ≤ 1/20.
-/
import FH.V22_Marked
import FH.RF_All
import FH.U_F20
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

/-- A fixed interior cube that fits every admissible placement of the centred gate. -/
structure Seat (Q R : Box) (D : ℝ) : Prop where
  parent : Q.IsCube
  side : Q.s = D
  large : 65536 ≤ D
  box : R.IsCube
  len : R.s = D/16
  gap : Inset Q R (7/16*D)

theorem seat (hc : Q.IsCube) (hs : Q.s = D) (hd : 65536 ≤ D) : ∃ R, Seat Q R D := by
  have ht : 0 < D/16 := by linarith
  let z : ℤ := ⌊15/32*D⌋
  let l := Lof (D/16)
  let R : Box := ⟨Q.x1+z,Q.x2+z,l,l,Q.t0+15/32*D,D/16,D/16,
    ⟨(Q.x1+z,Q.x2+z),false,false,false⟩,ht⟩
  have lp : |(l:ℝ) - D/16| ≤ 128 := FH.Lof_near ht.le
  have dv : b₀ ∣ l := dvd_mul_right _ _
  have hr : R.IsCube := ⟨⟨by simp [R],by simp [R],dv,dv⟩,rfl,by norm_num [R,b₀];exact lp,rfl⟩
  refine ⟨R,hc,hs,hd,hr,rfl,?_⟩
  obtain ⟨_,he,hv,h⟩ := hc
  rw [hs] at hv h
  norm_num [b₀,abs_le] at hv lp
  have z₁ : (z:ℝ) ≤ 15/32*D := Int.floor_le _
  have z₂ : 15/32*D < (z:ℝ)+1 := Int.lt_floor_add_one _
  constructor <;> simp only [R,Int.cast_add,Box.t1,← he] <;> linarith

namespace Seat
variable (p : Seat Q R D)
include p
theorem limits : Limits Q D := by
  obtain ⟨_,he,hv,h⟩ := p.parent
  rw [p.side] at hv h
  norm_num [b₀,abs_le] at hv
  unfold Limits; rw [← he]; constructor <;> [skip;constructor] <;> linarith [p.large]

theorem size : Large R (D/32) := by
  obtain ⟨_,he,hv,h⟩ := p.box
  rw [p.len] at hv h
  norm_num [b₀,abs_le] at hv
  unfold Large; rw [← he]; constructor <;> [skip;constructor] <;> linarith [p.large]

theorem division : Nonempty (Division Q R (D/32) D) :=
  divide p.limits (p.gap.weak (by linarith [p.large])) p.size (by linarith [p.large])

theorem mass : (D/32)^3 ≤ R.vol := by
  obtain ⟨a,b,h⟩ := p.size
  have d : 0 ≤ D/32 := by linarith [p.large]
  unfold Box.vol
  rw [pow_succ, sq]
  gcongr

theorem cap : Q.vol ≤ 2*D^3 := (RiskF.cube p.parent p.side (by linarith [p.large])).2.2

theorem inside (hd : d ≤ 1/20) (h : s = (1-8*d)*D)
    (k : A.IsCube) (z : A.s = s) (m : Inset Q A (5/2*d*D)) :
    Inset A R (3*(d*D)) := by
  obtain ⟨_,he,hv,ht⟩ := p.parent
  rw [p.side] at hv ht
  obtain ⟨_,e,a,b⟩ := k
  rw [z] at a b
  norm_num [b₀,abs_le] at a hv
  obtain ⟨i,j,l,n,o,q⟩ := m
  obtain ⟨I,J,L,N,O,T⟩ := p.gap
  have l₁ := p.large
  have l₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ D by linarith)
  simp only [Box.t1,← he,← e] at n q N T
  constructor
  · linarith
  · linarith
  · linarith
  · rw [← e];linarith
  · linarith
  · unfold Box.t1;linarith

end Seat
#print axioms Seat.inside
#print axioms Seat.division
end FH.Fp21
