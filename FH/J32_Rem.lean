/- A bound on an unresolved partial slice uses both the per-cell
   cutoff and the sum of actually crowded hits. -/
import FH.J32_Move
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J32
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


lemma partial_bound (h : J22.Contact W B T) (u : T.f.temporal = false)
    (eq : E = (J22.rect B T).rel V) (nt : Starts W ℓ) (t : ℝ)
    (hd : (n:ℝ)*d = E.dt) (p : 0 ≤ d) (hj : j < n) :
    |pre (slice E d j) V ℓ t| ≤
      2*wsum ℓ (fun e => tick (inWin W B T (V.t0+(slice E d j).t) d e)) := by
  induction ℓ with
  | nil => simp [pre,seg,wsum]
  | cons e ℓ ih =>
    have i := ih (fun x a => nt x (List.mem_cons_of_mem _ a))
    simp only [pre,seg,wsum,List.map_cons,List.sum_cons] at i ⊢
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ i)
    split
    · rw [within hd p hj]
      split
      · next x =>
        simp only [inWin,x.1,x.2,and_self,and_true]
        rw [eq]
        exact per_move h u (nt _ List.mem_cons_self) V
      · rw [abs_zero]; exact mul_nonneg (by norm_num) (tick_nn _)
    · rw [abs_zero]; exact mul_nonneg (by norm_num) (tick_nn _)

lemma partial_ok (h : J22.Contact W B T) (u : T.f.temporal = false)
    (eq : E = (J22.rect B T).rel V) (nt : Starts W ℓ) (t : ℝ)
    (reg : J20.Valid m ℓ) (thr : 0 ≤ threshold P m)
    (width : T.width B = r) (dt : E.dt = r)
    (hd : (n:ℝ)*d = r) (p : 1 ≤ d)
    (scale : 3*(m:ℝ)^(2*P.σ) ≤ η*n) (hj : j < n) :
    |pre (slice E d j) V ℓ t| ≤ 4*η*r^2 + 2*extra P m W ℓ (B,T) := by
  have p₁ := zero_le_one.trans p
  have z : 0 ≤ r := by rw [← hd]; positivity
  refine (partial_bound h u eq nt t (hd.trans dt.symm) p₁ hj).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (J32.count reg h.panel thr p _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  · rw [width]
    have a := mul_le_mul_of_nonneg_left scale (show 0 ≤ 4*r*d by positivity)
    linarith only [a,congrArg (fun x => 4*η*r*x) hd]

end FH.J32
#print axioms FH.J32.partial_ok
