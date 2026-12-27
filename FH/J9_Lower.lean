/- The conditional mass in a placed good cell, under the original tilt. -/
import FH.J9_Budget
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.DR FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j k : ℕ} {z v : V3_D} {D δ : ℝ}


variable {V : Box} {hk : 5 ≤ k} {a ω r rj str E : ℝ}

lemma Hit.lower_bound (h : Hit S Q lam a ω z v V k hk)
    (hS : FH.KQ.Sup S Φ) (h16 : str ≤ 16) (hb : FHG.n3 (a • z) ≤ 1)
    (hl : Best S str Q (a • z) lam)
    (h0 : (((openSup S str Q (a • z)).toReal : ℝ) : EReal) = openSup S str Q (a • z))
    (h1 : ((S.P.p * Q.vol + a^2*Q.vol*(rj-δ/100):ℝ):EReal) ≤ openSup S str Q (a • z))
    (hd : 0 < δ) (q0 : r - δ/100 ≤ rj)
    (geo : Layout Q (coreBox V k hk) (floorSize V.s k) D)
    (vol : Q.vol ≤ 8*(coreBox V k hk).vol)
    (q : Quote S (a • z) (floorSize V.s k) D (S.P.p + a^2*r) E)
    (e0 : E ≤ δ/100 * (a^2*(coreBox V k hk).vol))
    (s0 : J9.seam S.P.τ * D^2 + 5 ≤ E) (l0 : 4 * allowance S.P V.s ≤ E) :
    ∃ (F : Finset ℕ) (d : ℕ → CoreDatum) (G : ∀ i, Set (Fin (d i).n → ℝ)),
      Cells S.P a ω v V k hk F d G ∧
      lower (S.P.p * (coreBox V k hk).vol + a^2 * (coreBox V k hk).vol * (r-δ))
        (mass S (a • z) (coreBox V k hk) F d G) := by
  obtain ⟨f,m,rds,u⟩ := h
  obtain ⟨F,d,G,cells,cap,reads⟩ := J9.choose rds
  have hi := u.trans (mul_le_mul_left' (collect hS hb q geo (hl.wall16 h16)
    cells.toFamily cap m reads) _)
  rw [← mul_assoc, er_exp] at hi
  refine ⟨F,d,G,cells,cancel ?_ hi⟩
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hl.near
  exact (arithmetic hd (F8.volume_nn Q) vol q0 e0 s0 l0).trans
    (sub_le_sub (EReal.coe_le_coe_iff.1 (h1.trans_eq h0.symm)) le_rfl)

end FH.J9
#print axioms FH.J9.Hit.lower_bound
