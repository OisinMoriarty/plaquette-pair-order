/- One exceptional event covers both initial and final segment
   violations for the original spatial tile. -/
import FH.J32_Rem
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


lemma discrepancy (h : J22.Contact W B T) (u : T.f.temporal = false)
    (eq : E = (J22.rect B T).rel V) (nt : Starts W ℓ) (m : Moves Q ℓ)
    (lam : Record) (g : ℝ → Prop) [DecidablePred g] :
    |(sumDn ((onTile B (J10.read W lam ℓ) T).filter fun a => decide (g a.t)):ℝ)| =
      |seg E V ℓ g| := by
  have a := congrArg abs (J22.segment h u nt m V lam g)
  rw [abs_neg,abs_mul,show |J22.sgn T.f| = 1 from
    by cases T.f <;> simp [J22.sgn],one_mul,← eq] at a
  exact a

lemma protects (h : J22.Contact W B T) (u : T.f.temporal = false)
    (eq : E = (J22.rect B T).rel V) (nt : Starts W ℓ) (ok : Moves Q ℓ)
    (reg : J20.Valid m ℓ) (thr : 0 ≤ threshold P m)
    (width : T.width B = r) (z : Across E i₀ r)
    (hd : (n:ℝ)*d = r) (p : 1 ≤ d)
    (scale : 3*(m:ℝ)^(2*P.σ) ≤ η*n)
    (hp : 0 ≤ η) (tol : 16*η = P.h₀)
    (debt : J31.loss E i₀ V ℓ η d n ≤ η*r^2)
    (hot : extra P m W ℓ (B,T) ≤ η*r^2) (lam : Record) :
    ¬ Bad P P.h₀ B (J10.read W lam ℓ) T := by
  rw [Bad,if_neg (by simp [u])]
  rintro ⟨t,a⟩
  have rp : 0 ≤ r := by linarith [h.panel.width]
  have f := J31.safe z hd (zero_le_one.trans p) rp (J21.extra_nn ..) hp debt hot
    (fun _ hj => partial_ok h u eq nt t reg thr width z.dt hd p scale hj)
  rw [tol] at f
  rw [width,discrepancy h u eq nt ok lam (fun x => x<t),
    discrepancy h u eq nt ok lam (fun x => t≤x)] at a
  exact a.elim (not_lt.mpr f.1) (not_lt.mpr f.2)

end FH.J32
#print axioms FH.J32.protects
