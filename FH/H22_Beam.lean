import FH.H22_Column
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {f : Vec → ℝ}
local notation "vW" => FH.QG.SH.MF.wire

theorem beam (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (P : Params) (w : Word) (l : List Timed) :
    |(∑ x ∈ Q.sites, ∫ t in Q.t0..Q.t1,
      (((wordAt w l t x).n:ℝ) - P.ν) * wallGrad Q f x t)
      - 3*K*vertical P (display h g).val Q w l|
      ≤ (2+|P.ν|)*(K*(3/2^j))*Q.vol := by
  rw [vertical_set]
  have e := integral_finset_sum Q.sites
    (f := fun x t => vW P (display h g).val x t w l)
    (fun x _ => column_int (display h g).val_unit P w l x Q)
  unfold totalWire
  rw [e,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun x hx => column h p g P w l hx)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,FH.F4.card_sites,Box.vol]
  ring

#print axioms beam
end FH.H22
