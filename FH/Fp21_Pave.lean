/-
FH.Fp21_Pave. A sharp estimate for the frame built from much smaller cubes.
-/
import FH.Fp21_Frame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

variable {x : ℝ} {n : ℕ}
open FH.R4

theorem score_room (hu : 0 < u) (h : Large Q u) (v : ℝ) :
    score Q v ≤ 3 * (Q.vol/u) :=
  (cost_mono Q (miss_le _ _) (miss_le _ _) (miss_le _ _)).trans
    (cost_le Q hu (by simpa using h.1) (by simpa using h.2.1) (by simpa using h.2.2))

/-- A finite mesh. Only the residual strips pay the full coarse bound. -/
theorem pave (hc : Paper rk c) (hd : 0 < c.D) (hn : 1 ≤ (n:ℝ)) (nd : b₀ ∣ n)
    (hs : (n:ℝ) ≤ c.D/32) (hx : c.P.p ≤ x) (hm : 0 ≤ M)
    (sharp : Cubes rk c b n x)
    (raw : ∀ V : Box, Large V n → ∀ G, Bound rk c G (fixed c.P G b) V n ((c.P.p+M)*V.vol)) :
    Edges rk c b (x + toll c.P / n + 192*M*(n/c.D)) := by
  have hp : (0:ℝ) < n := by linarith
  intro Q h G
  have hq : Large Q n := ⟨hs.trans h.1,hs.trans h.2.1,hs.trans h.2.2⟩
  have y : 0 ≤ 2*(n:ℝ)*M := by positivity
  have H : ∀ V : Box, Block V n → Bound rk c G (fixed c.P G b) V n
      (x*V.vol + 2*(n:ℝ)*M*score V n) := by
    intro V hv
    rcases score_alt nd hp hv with k|k
    · exact (sharp V k.1 hv.side G).mono
        (le_add_of_nonneg_right (mul_nonneg y (score_nn _ _)))
    refine (raw V hv.lg G).mono ?_
    rw [div_le_iff₀ hp] at k
    linarith only [mul_le_mul_of_nonneg_right hx (volume_nn V),
      mul_le_mul_of_nonneg_right k hm]
  refine (panel_linear hc (fixed_add _ _ _) (fixed_meas _ _ _) hn hq
    (by linarith : (n:ℝ) ≤ c.D) y H).mono ?_
  have z := mul_le_mul_of_nonneg_left (score_room (by positivity) h (2*(n:ℝ))) y
  refine (add_le_add le_rfl (add_le_add le_rfl z)).trans_eq ?_
  ring

#print axioms pave
end FH.Fp21
