/- If a charged tile failed but its crowded hits were small, the
   accumulated spatial strip debt must exceed the cutoff. -/
import FH.J33_Proxy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J33
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}


lemma cold (h : J22.Contact W B T) (u : T.f.temporal = false)
    (eq : E = (J22.rect B T).rel V) (nt : Starts W ℓ) (ok : Moves Q ℓ)
    (reg : J20.Valid m ℓ) (thr : 0 ≤ threshold P m)
    (width : T.width B = r) (z : Across E i₀ r)
    (hd : (n:ℝ)*d = r) (p : 1 ≤ d)
    (scale : 3*(m:ℝ)^(2*P.σ) ≤ tol P*n) (hp : 0 < tol P) (lam : Record) :
    er (tick (flag P m W lam ℓ (B,T))) ≤
      er (1/(tol P*r^2)) * settled P E i₀ (tol P) d n lam V ℓ := by
  rw [J31.settled_eq z]
  unfold tick
  split
  · next hit =>
    have huge : tol P*r^2 < J31.loss E i₀ V ℓ (tol P) d n := by
      have hot := hit.2
      simp only [width] at hot
      apply lt_of_not_ge
      exact fun l => J32.protects h u eq nt ok reg thr width z hd p scale hp.le
        (by unfold tol; ring) l hot lam hit.1
    have rp : 0 < r := by linarith [h.panel.width]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul]
    exact huge.le
  · simp

end FH.J33
#print axioms FH.J33.cold
