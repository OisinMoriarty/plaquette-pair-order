/-
  Every trial and its nearest neighbours fit strictly inside the box holding its flag reserve.
-/
import FH.SH_MAdmission
import FH.F_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

structure Nest (Q R : Box) : Prop where
  lo1 : Q.x1+1 ≤ R.x1
  hi1 : R.x1+R.L1+1 ≤ Q.x1+Q.L1
  lo2 : Q.x2+1 ≤ R.x2
  hi2 : R.x2+R.L2+1 ≤ Q.x2+Q.L2
  t0 : Q.t0 < R.t0
  t1 : R.t1 < Q.t1

theorem round_inner {x y r u : ℝ} {a : ℤ} {L : ℕ}
    (hr : 256 ≤ r) (hl : r ≤ u) (hu : u ≤ 2*r)
    (hy : -(1/8*u) ≤ y ∧ y ≤ 1/8*u)
    (hlo : a - (1/2:ℝ) ≤ x-16*r) (hhi : x+16*r ≤ a+L-(1/2:ℝ))
    (o : ℤ) (b : Bool) :
    a+1 ≤ rndR o b (x+1/2+y-Lof u/2) ∧
      rndR o b (x+1/2+y-Lof u/2)+Lof u+1 ≤ a+L := by
  have h1 := abs_le.1 (Lof_near (by linarith : 0 ≤ u))
  have h2 := abs_le.1 (rndR_near o b (x+1/2+y-Lof u/2))
  have e : (a:ℝ)+1 ≤ rndR o b (x+1/2+y-Lof u/2) ∧
      (rndR o b (x+1/2+y-Lof u/2):ℝ)+Lof u+1 ≤ (a:ℝ)+L := by constructor <;> linarith
  exact_mod_cast e

theorem trial {Q : Box} {F : Flag} (hr : 256 ≤ F.r) (he : Q.deep F.x (16*F.r))
    (ph : Phase) {u : ℝ} (hu : u ∈ Set.Icc F.r (2*F.r))
    {v : V3} (hv : v ∈ cubeS (1/8) u) : Nest Q (cand ph F.x u v) := by
  have hp : 0 < u := by linarith [hu.1]
  have a : (F.x.1 - 16*F.r,F.x.2.1-16*F.r,F.x.2.2-16*F.r) ∈ Q.set :=
    he (by simp only [Q3,Set.mem_setOf_eq,abs_le];refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
  have b : (F.x.1 + 16*F.r,F.x.2.1+16*F.r,F.x.2.2+16*F.r) ∈ Q.set :=
    he (by simp only [Q3,Set.mem_setOf_eq,abs_le];refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
  obtain ⟨⟨s,t⟩,⟨p,q⟩,f,g⟩ := hv
  obtain ⟨a1,-,a2,-,a3,-⟩ := a
  obtain ⟨-,b1,-,b2,-,b3⟩ := b
  obtain ⟨l1,h1⟩ := round_inner hr hu.1 hu.2 ⟨s,t⟩ a1 b1 ph.o.1 ph.up1
  obtain ⟨l2,h2⟩ := round_inner hr hu.1 hu.2 ⟨p,q⟩ a2 b2 ph.o.2 ph.up2
  refine ⟨l1,h1,l2,h2,?_,?_⟩
  · simp only [cand];linarith [hu.2]
  · change _ + (if 0 < u then u else 1) < Q.t1
    rw [if_pos hp];simp only [cand];linarith [hu.2]

theorem Nest.hold {Q R : Box} (h : Nest Q R) {x : Site} (hx : x ∈ R.sites) :
    x ∈ Q.sites ∧ (∀ b, nbr x b ∈ Q.sites) ∧ ∀ y b, nbr y b = x → y ∈ Q.sites := by
  obtain ⟨a,b,c,d,-,-⟩ := h
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hx ⊢
  refine ⟨by omega,fun t => ?_,fun y t he => ?_⟩
  · cases t <;> simp [nbr] <;> omega
  · cases t <;> simp only [nbr,Prod.ext_iff,Bool.false_eq_true,↓reduceIte] at he <;> omega

#print axioms trial
#print axioms Nest.hold
end FH.QG.SH.MF
