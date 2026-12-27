import FH.H22_Whole
import FH.H22_Nu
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
open FH.QG.SH.MF.Tr

theorem expend (hν : α ≤ 3+β) (hb : 0 ≤ β)
    (hv : 0 ≤ D) (hx : 0 ≤ N) (he : 0 ≤ M) (hk : 0 ≤ K) (j : ℕ) :
    N*(K*(10/2^j)) + (2+α)*(K*(3/2^j))*(4*D^3) + M*(K*(22/2^j)) ≤
    (64+12*β)*K*(N+24*M+D^3)/2^j := by
  calc
    _ = K*(10*N+12*(2+α)*D^3+22*M)/2^j := by ring
    _ ≤ K*((64+12*β)*(N+24*M+D^3))/2^j := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hν (pow_nonneg hv 3),
        mul_nonneg hb hx,mul_nonneg hb he,pow_nonneg hv 3]
    _ = _ := by ring

theorem Genuine.work_error (a : Genuine rk c w fl) (h : panel w.Q j)
    (p : FHE.Smooth f) (g : Nice (FHE.grad f) K) (prior : FH.U.SPrior rk Y c) :
    |work c w fl (wallProbe w.Q f) (wallGrad w.Q f) -
      form (watch c w) fl (boardN j) (blocks w.Q j) (FHE.grad f ∘ corner j)| ≤
    (64+12*|Y.Cst|)*K*(massBound (watch c w) fl+c.D^3)/2^j := by
  have hv : 0 ≤ c.D := by rw [←a.cube.2];exact h.volume.1.le
  rw [total_field h g,work,B.Xpath,FH.QG.SH.MF.current,
    add_right_comm _ _ (vertical _ _ _ _ _),add_comm (aggregate _ _ _ + _) _]
  refine (le_trans ?_ (expend (prior_nu prior) (abs_nonneg _) hv
    (Nat.cast_nonneg fl.1) (Nat.cast_nonneg (nFull w.Q w.G)) g.pos.le j))
  simp only [div_eq_mul_inv,Wit.h] at *
  have m := abs_le.mp (a.move_error h p g)
  have s := abs_le.mp (a.beam_error h p g)
  have e := abs_le.mp (a.edge_error h p g)
  simp only [div_eq_mul_inv,Wit.h] at m s e
  rw [abs_le]
  constructor <;> linarith

#print axioms Genuine.work_error
end FH.H22
