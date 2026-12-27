/-
FH.Ins_Free. Integrating out every unselected event, including all free pins.
-/
import FH.Ins_Total
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.DR
open FH.HX.Sh (fib_append)
variable {ℓ M : List Ev}

variable {g : ℝ} {b : Fin 3 → ℝ} {Φ : MPot} {ext : ExtM}

open FH.HX.Sh (ms up_eq up_meas MM J J_mul J_le Sx ms_list ms_nodup)
variable {c : Case} {w : Wit}

def rate (P : Params) (Λ : ℝ) := 2 * P.τ * Real.exp (3*Λ+92)
theorem rate_pos (P : Params) (Λ : ℝ) : 0 < rate P Λ := by
  have := P.hτ; unfold rate; positivity

theorem rate_eq (P : Params) (Λ : ℝ) (n : ℕ) :
    er (rate P Λ ^ n) = BP.E ((3*Λ+72)*n) * er ((2*P.τ)^n) * BP.E (20*n) := by
  have := P.hτ
  rw [rate,mul_pow,← Real.exp_nat_mul,show (n:ℝ)*(3*Λ+92)=(3*Λ+72)*n+20*n by ring,
    ENNReal.ofReal_mul (by positivity),Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold BP.E
  ac_rfl

theorem free (hm : U.MeasOk rk) (pf : U.PotOkM c.P.ε₀ c.Φ)
    (hg : 0 ≤ c.g) (h1 : c.g ≤ 1) (hb : n3 w.b ≤ 1)
    (he : ∀ i, Interior w.Q (ts i) (ev i)) (ht : StrictMono ts) (hΛ : 0 ≤ Λ) :
    J w.Q.t0 w.Q.t1 (fun M => total c w w.G (ms ts ev + M)) ≤
      er (rate c.P Λ ^ n) * blank rk c w (join w.G (inserted ts ev Λ)) := by
  rw [← total_eq hm pf hg,← J_mul (total_mm hm pf w _)]
  refine J_le (Set.finite_range ts).countable fun N t f h hS => ?_
  obtain ⟨N',t',f',h',q,r⟩ := sort_joint (f:=ev) (ev:=f) ht h.1 hS
  rw [← q,total,total,pulled _ _ _ _ _ h',pulled _ _ _ _ _ h.1,rate_eq]
  exact (mul_le_mul' (coeff_bound (c:=c) he ht hΛ hb)
    (bind (lam:=w.wall) (G:=w.G) (ext:=w.ext) (Λ:=Λ) hg h1 hb pf he r
      (srt_ofFn f' h'))).trans_eq (by ac_rfl)

#print axioms free
end FH.Ins
