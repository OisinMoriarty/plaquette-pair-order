/-
FH.Ins_Cost. Cost compared with the actual marked potential for an arbitrary exterior and an arbitrary list of existing markers.
-/
import FH.Ins_Sum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.HX.Sh FH.DT
variable {a b : List Timed} {Φ : MPot} {ε : ℝ}

theorem phi_join (pf : U.PotOkM ε Φ) (Q : Box) (e : ExtM) (G L : Graph)
    (w : Word) (p : ∀ x, alx x a = alx x b) :
    PhiOnM Φ Q e G.marks ⟨w,a⟩ - PhiOnM Φ Q e (join G L).marks ⟨w,b⟩ ≤
      2 * ((mt L.marks).card * ε) := by
  cases e with
  | open_ => exact loss pf Q .open_ G L [] (agree p w)
  | cond h m => exact loss pf Q (.cond h) G L m (agree_ext p w h)

theorem phi_ins (pf : U.PotOkM ε Φ) (Q : Box) (e : ExtM) (G : Graph)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (Λ : ℝ) (w : Word) (p : ∀ x, alx x a = alx x b) :
    PhiOnM Φ Q e G.marks ⟨w,a⟩ - PhiOnM Φ Q e (join G (inserted ts ev Λ)).marks ⟨w,b⟩ ≤
      20 * n := by
  have t : ((mt (inserted ts ev Λ).marks).card:ℝ) ≤ (n:ℝ) * 10 := by exact_mod_cast mt_card ts ev Λ
  refine (phi_join pf Q e G (inserted ts ev Λ) w p).trans ?_
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (mt (inserted ts ev Λ).marks).card) pf.small]
#print axioms phi_ins
end FH.Ins
