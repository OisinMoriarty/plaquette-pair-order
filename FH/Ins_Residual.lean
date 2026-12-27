/-
FH.Ins_Residual. The precise residual after paying the graph bound, the displaced activity, the flags and the witness denominator.
-/
import FH.Ins_Gauge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.T FH.F8 FH.QG.SH
variable {X : FHG.Fix3} {Cs ps B C Cb C₀ K β γ : ℝ} {c : Case} {w : Wit}

variable {R Cw Z : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

theorem awards {Fl : List Flag} (h : FlagsOk c.P c.r₀ c.D w.Q Fl)
    (hr : 0 ≤ c.r₀) (d : 1 ≤ c.D) (dl : 0 ≤ c.P.δ) :
    reward Fl ≤ 2*F7.load Fl := by
  have a := Real.rpow_le_one_of_one_le_of_nonpos d (neg_nonpos.mpr dl)
  have b : ∀ F ∈ Fl, F.rho ≤ 2 := fun F u => by linarith [(h.coef F u).2]
  have t : ∀ F ∈ Fl, 0 ≤ F.r := fun F u => hr.trans (h.scale F u).1
  clear h
  induction Fl with
  | nil => simp [reward,F7.load]
  | cons F L ih =>
    have p := ih (fun y q => b y (List.mem_cons_of_mem F q)) (fun y q => t y (List.mem_cons_of_mem F q))
    have y := mul_le_mul_of_nonneg_right (b F (List.mem_cons_self ..))
      (Real.rpow_nonneg (t F (List.mem_cons_self ..)) (3/2:ℝ))
    rw [show reward (F::L) = F.rho*F.r^(3/2:ℝ)+reward L by simp [reward],
      show F7.load (F::L) = F.r^(3/2:ℝ)+F7.load L by simp [F7.load]]
    linarith only [p,y]

theorem residual (h : U.WitOk rk w c Cw) (hr : 0 ≤ c.r₀) (d : 512 ≤ c.D) (hs : 0 ≤ c.P.σ)
    (hδ : 0 ≤ c.P.δ) (hb : 0 < B) (hc : 0 < C) (g : 0 ≤ γ)
    (u : F7.units w.Q w.G w.Fl ≤ R*c.D^c.P.δ*w.A c γ) :
    reward w.Fl + cost c w B C + Z - c.P.p*w.Q.vol + w.B + γ ≤
      (2*R + F7.boundC c.P B C)*c.D^c.P.δ*w.A c γ + Z := by
  have k := F7.bound_refund hb hc g h.cube.1 h.cube.2 d hs
  have p := awards h.flags hr (by linarith) hδ
  have dl : 1 ≤ c.D := by linarith
  have e : 0 ≤ F7.level c.P c.D * w.Q.vol := by
    have t := w.Q.hlen;unfold F7.level Box.vol;positivity
  have a : 0 ≤ w.A c γ := by unfold Wit.A;positivity
  have b := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (F7.boundC_pos c.P hb hc).le (Real.one_le_rpow dl hδ)) a
  unfold F7.units at u
  unfold cost
  linarith only [k,p,u,b,e,Nat.cast_nonneg (α:=ℝ) (nFull w.Q w.G)]
#print axioms residual
end FH.Ins
