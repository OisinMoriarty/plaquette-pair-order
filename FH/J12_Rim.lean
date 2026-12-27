/- A small rigid translation of the virtual cube leaves a macroscopic
   margin on all six sides of the core. -/
import FH.J11_Concentration
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}


def Room (d : ℝ) (k : ℕ) (cp : ℕ) : Prop :=
  0 < d ∧ 1 ≤ cp ∧ 1024*k ≤ d ∧ 128*k ≤ floorSize d k ∧ 2*cp ≤ floorSize d k

lemma clearance {L : ℕ} {x y : ℤ} (e : (L:ℝ) = d)
    (lo : 0 ≤ (x:ℝ)) (hi : (x:ℝ) ≤ floorSize d k) (hk : 5 ≤ k)
    (h : Room d k cp) (dx : (b₀:ℤ) ∣ x-y) (dl : b₀ ∣ L) (up : Bool) :
    let i := xplane y up x (x+L) k 2
    let j := xplane y up x (x+L) k (2^k-2)
    floorSize d k ≤ i ∧ i + ((j-i).toNat:ℝ) + floorSize d k ≤ d := by
  intro i j
  have t := J8.level hk
  have a := abs_le.1 (QF.xp_ideal y up x L dx dl k 2 (by omega))
  have b := abs_le.1 (QF.xp_ideal y up x L dx dl k (2^k-2) (by omega))
  rw [Nat.cast_sub (by omega)] at b
  push_cast at a b
  rw [e] at a b
  have m : floorSize d k = d/2^k/2 := by rw [floorSize,pow_succ]; field_simp
  have f : ((2:ℝ)^k-2) * (d/2^k) = d - 2*(d/2^k) := by
    rw [sub_mul,mul_div_cancel₀ _ (by positivity)]
  rw [f] at b
  have end1 : (j:ℝ)+floorSize d k ≤ d := by
    unfold j
    linarith only [h.2.2.2.1,b.2,hi,m]
  have end2 : (i:ℝ)+floorSize d k ≤ d := by
    unfold i
    linarith only [h.2.2.2.1,a.2,hi,m,(J8.gap hk h.1.le).2,h.1]
  refine ⟨?_,?_⟩
  · unfold i;linarith only [a.1,lo,h.2.2.2.1,m,h.1]
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _)]
    by_cases le : 0 ≤ j-i
    · rw [Int.toNat_of_nonneg le,Int.cast_sub];linarith
    · rw [Int.toNat_of_nonpos (le_of_not_ge le),Nat.cast_zero,Int.cast_zero,add_zero]; exact end2

lemma in_core (h : Room d k cp) (hk : 5 ≤ k)
    (hQ : Q.x1 = 0 ∧ Q.x2 = 0 ∧ Q.t0 = 0 ∧ (Q.L1:ℝ) = d ∧ (Q.L2:ℝ) = d ∧ Q.len = d)
    (hV : V.IsNearCube 0) (e : V.s = d)
    (x : 0 ≤ (V.x1:ℝ)) (x' : (V.x1:ℝ) ≤ floorSize d k)
    (y : 0 ≤ (V.x2:ℝ)) (y' : (V.x2:ℝ) ≤ floorSize d k)
    (t : 0 ≤ V.t0) (t' : V.t0 ≤ floorSize d k) :
    FHGR.InB Q (coreBox V k hk) (floorSize d k) := by
  obtain ⟨⟨i,j,u,w⟩,e1,e2,e3⟩ := hV
  have a := clearance ((sub_eq_zero.1 (abs_nonpos_iff.1 e1)).trans e) x x' hk h i u V.ph.up1
  have b := clearance ((sub_eq_zero.1 (abs_nonpos_iff.1 e2)).trans e) y y' hk h j w V.ph.up2
  have c := (sub_eq_zero.1 (abs_nonpos_iff.1 e3)).trans e
  have z := J8.dim_core (Q := V) ⟨⟨i,j,u,w⟩,e1,e2,e3⟩ hk (e.symm ▸ h.2.2.1)
  have l : floorSize d k ≤ V.s/2 := by
    rw [e,floorSize,pow_succ]
    exact div_le_div_of_nonneg_left h.1.le (by norm_num)
      (by have p := one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 2); linarith)
  have m : floorSize d k = d/2^k/2 := by rw [floorSize,pow_succ]; field_simp
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hQ
  refine ⟨by unfold floorSize; have := h.1; positivity,?_,?_,?_,?_,?_,?_,
    l.trans z.lo1,l.trans z.lo2,l.trans z.lo3⟩
  · rw [q1,Int.cast_zero,sub_zero]; exact a.1
  · rw [q1,Int.cast_zero,zero_add,q4]
    simp only [coreBox]; dsimp only at a; linarith only [a.2]
  · rw [q2,Int.cast_zero,sub_zero]; exact b.1
  · rw [q2,Int.cast_zero,zero_add,q5]
    simp only [coreBox]; dsimp only at b; linarith only [b.2]
  · simp only [coreBox,tplane,c,q3];push_cast; rw [mul_comm d, mul_div_assoc]; linarith only [m,t,l,h.1,(J8.gap hk h.1.le).1]
  · simp only [coreBox,Box.t1,tplane,c,q3,q6];push_cast
    rw [mul_comm d 2, mul_div_assoc, mul_sub,mul_one,mul_div_left_comm d 4]
    linarith only [m,t',(J8.gap hk h.1.le).1]

end FH.J12
#print axioms FH.J12.in_core
