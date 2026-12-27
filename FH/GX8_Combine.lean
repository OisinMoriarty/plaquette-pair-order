/-
FH.GX8_Combine. The larger of the two penalties certifies their sum, with one quarter of the exponent.
-/
import FH.GX8_Clock
import FH.GX8_Small
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

def charge (P : Params) (D : ℝ) (Q : Box) (fl : FreeList) :=
  short (size P D) fl + clock (capList P D Q) (size P D) fl

theorem together (h : 0 < P.K) (d : 0 < Q.s) :
    Ins.Selects Q (fun fl => E (charge P Q.s Q fl/4)) (invoice Q (size P Q.s)) := by
  have a : 0 ≤ size P Q.s := by unfold size ratio;positivity
  intro n ts ev s b
  let fl : FreeList := ⟨n,ts,ev⟩
  let t := size P Q.s
  let u := short t fl
  let v := clock (capList P Q.s Q) t fl
  change ∃ (m : ℕ) (s : Fin m → ℝ) (e : Fin m → FreeEvent), StrictMono s ∧ Legal Q e ∧
    (lst s e).Sublist (lst ts ev) ∧ E ((u+v)/4) ≤ invoice Q t m s e
  rcases le_total v u with l|l
  · obtain ⟨m,x,y,p,q,r,g⟩ := pairs Q a n ts ev s b
    exact ⟨m,x,y,p,q,r,(BP.E_le (by linarith only [l] : (u+v)/4 ≤ u/2)).trans g⟩
  obtain ⟨m,x,y,p,q,r,g⟩ := chosen a (caps h d) n ts ev s b
  exact ⟨m,x,y,p,q,r,(BP.E_le (by linarith only [l] : (u+v)/4 ≤ v/2)).trans g⟩

theorem exponential (k : Ins.Law rk c w γ C) (h : 0 < c.P.K)
    (hc : w.Q.IsCube) (e : w.Q.s = c.D) (d : 256 ≤ c.D)
    (u : Ins.rate c.P (Ins.cap c) ≤ c.D) (s : bound c.P c.D ≤ 1/2) :
    w.E rk c (fun fl => E (charge c.P c.D w.Q fl/4)) ≤
      E (C*c.D^c.P.δ*w.A c γ+(w.Q.len+1)) := by
  have x : 256 ≤ w.Q.s := e.symm ▸ d
  have t := together (Q:=w.Q) h (show 0 < w.Q.s by linarith)
  have j := estimate (P:=c.P) hc x (u.trans_eq e.symm)
  rw [e] at t j
  exact k (invoice_ms _ _) t (total (Ins.rate_pos _ _).le (j.trans s))
#print axioms exponential
end FH.GX8
