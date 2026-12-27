/-
  Partition the cost reserved for terminals. A raw face passes to
  four children, and every inherited action is assigned to one child
  only. The terminal reserve decreases under any legal split.
-/
import FH.SH_ROver
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {C U : ℝ} {d : ℝ → ℝ} {z : V8 → Record}

open Finset

def basis (P : Params) (h : ℝ) (W : Box) (r : Record) (I : Finset Face) :=
  2 * (P.B:ℝ) * I.card * W.s^2 + 8 * ledger P 0 (badCost P h) W r I
def mass (P : Params) (h D C : ℝ) (W : Box) (r : Record) (I : Finset Face) :=
  (1 + C) * basis P h W r I + ledger P 0 (overCost D C) W r I
def reserveT (P : Params) (h D C U : ℝ) (d : ℝ → ℝ) (W : Box) (r : Record) (I : Finset Face) :=
  U * mass P h D C W r I + 2 * D * tally (fee d I) r

theorem tally_nn (hd : ∀ t, 0 ≤ d t) (I : Finset Face) (r : Record) : 0 ≤ tally (fee d I) r := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨a,_,rfl⟩ := List.mem_map.1 hy
  unfold fee
  split
  · exact hd _
  · exact le_rfl

theorem basis_nn (P : Params) (h : ℝ) (hw : 0 ≤ W.s) (r : Record) (I : Finset Face) :
    0 ≤ basis P h W r I := by
  have := (bad_local P h).nonneg hw 0 r I
  unfold basis;positivity

theorem mass_nn (P : Params) (h D : ℝ) (hC : 0 ≤ C) (hw : 0 ≤ W.s) (r : Record) (I : Finset Face) :
    0 ≤ mass P h D C W r I := by
  have := (over_local P D C).nonneg hw 0 r I
  have := basis_nn P h hw r I
  unfold mass;positivity

theorem reserve_nn (hC : 0 ≤ C) (hU : 0 ≤ U) (hD : 0 ≤ D) (hd : ∀ t, 0 ≤ d t)
    (P : Params) (h : ℝ) (hw : 0 ≤ W.s) (r : Record) (I : Finset Face) :
    0 ≤ reserveT P h D C U d W r I := by
  have := mass_nn P h D hC hw r I
  have := tally_nn hd I r
  unfold reserveT;positivity

theorem reserve_congr {r' r''} (L : Link P W r I v r') (L' : Link P W r I v r'') (h D C U : ℝ)
    (d : ℝ → ℝ) :
    reserveT P h D C U d (ch W v) r' (A.junior I v) =
      reserveT P h D C U d (ch W v) r'' (A.junior I v) := by
  rw [reserveT,reserveT,L.fee_eq,L'.fee_eq,mass,mass,basis,basis,(bad_local P h).congr L L',
    (over_local P D C).congr L L']

theorem reserve_step (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    (hi : I.Nonempty) (hs : cut P h W r I) (L : ∀ v, Link P W r I v (z v))
    (hC : 0 ≤ C) (hU : 0 ≤ U) (d : ℝ → ℝ) :
    ∑ v, reserveT P h D C U d (ch W v) (z v) (A.junior I v) ≤ reserveT P h D C U d W r I := by
  have ctl := H.control n hi hs
  have split (g : Cost) (G : LocalCost P g) :
      ∑ v, ledger P 0 g (ch W v) (z v) (A.junior I v) ≤ ledger P 0 g W r I :=
    G.distribute ctl.big H.B_pos hs.1 L (by intro i;omega)
  have hb : ∑ v, basis P h (ch W v) (z v) (A.junior I v) ≤ basis P h W r I := by
    have hc : ∑ v, ((A.junior I v).card:ℝ) = (I.card:ℝ) * 4 := by exact_mod_cast A.four_sum I
    simp only [basis,ch_s]
    rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,hc]
    linarith only [split _ (bad_local P h)]
  have hm : ∑ v, mass P h D C (ch W v) (z v) (A.junior I v) ≤ mass P h D C W r I := by
    unfold mass
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) (split _ (over_local P D C))
  have hf : ∑ v, tally (fee d (A.junior I v)) (z v) = tally (fee d I) r := by
    simp_rw [fun v => (L v).fee_eq d]
    exact SH.inh_sum ctl.big ctl.rg _
  unfold reserveT
  rw [sum_add_distrib,← mul_sum,← mul_sum,hf]
  exact add_le_add (mul_le_mul_of_nonneg_left hm hU) le_rfl

#print axioms reserve_step
#print axioms reserve_congr
end FH.QG.SH.R
