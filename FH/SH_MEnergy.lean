/-
  Additivity of the slope and vertical tilt, with one surface allowance for the marked interaction and dropped flags.
-/
import FH.SH_MBorel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR
variable {u v : ι → Word} {Fl : List Flag} {Fi : ι → List Flag} {fee : ℝ}
variable {c : Case} {E : ExtM} {F : Tilt G}

def margin (I : Finset ι) (B : ι → Box) (ε₀ fee : ℝ) :=
  fee + 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀)

theorem Paths.energy_le (p : Paths I B Q lam G L ℓ u v) (D : Dv I B Q S)
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (he : FH.U.ExtOk E Q lam)
    (h0 : Valid Q lam G ℓ) (hw : Unrestr Q lam)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1)
    (hF : AddVert F) (hr : ∀ e, Full Q G e → F.edge e ≤ (G.edge e).charge)
    (hf : Retain I B Fl Fi fee) :
    energy c E Q lam G Fl F ℓ ≤ margin I B c.P.ε₀ fee +
      ∑ i ∈ I, energy c .open_ (B i) (recP (B i) lam L (u i) (v i)) G
        (Fi i) F (part (B i) ℓ) := by
  have h1 := net_sum D hr
  have h2 := hf.pay
  have h3 := (abs_le.mp (p.potential D hΦ he h0 hw ht)).2
  unfold energy margin
  rw [hF D p,p.occupation D,Finset.mul_sum]
  simp only [Finset.sum_add_distrib,act,recP]
  simp only [recP] at h3
  linarith only [h1,h2,h3]

theorem ex_sum (f : ι → ℝ) (I : Finset ι) :
    er (Real.exp (∑ i ∈ I, f i)) = ∏ i ∈ I, er (Real.exp (f i)) := by
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]

theorem exp_sum_le {x d : ℝ} {f : ι → ℝ} (h : x ≤ d + ∑ i ∈ I, f i) :
    er (Real.exp x) ≤ er (Real.exp d) * ∏ i ∈ I, er (Real.exp (f i)) := by
  rw [← ex_sum,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem src_le (D : Dv I B Q S) (c : Case) (G : Graph) :
    er (c.g ^ nSrc Q G) ≤ ∏ i ∈ I, er (c.g ^ nSrc (B i) G) := by
  simp only [ENNReal.ofReal_pow (g_nonneg c),Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_of_le_one (zero_le _) (ENNReal.ofReal_le_one.mpr (g_le c)) (src_sum D G)

#print axioms Paths.energy_le
#print axioms src_le
end FH.QG.SH.MF
