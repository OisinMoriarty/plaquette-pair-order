/-
FH.FM8_Score. Charge all full edges, all events and the actual short gaps on a marked witness, with the debt subtracted.
-/
import FH.FM8_Kernel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {X : Fixd} {w : Wit} {c : Case} {Cb M C : ℝ}

def score (w : Wit) (fl : FreeList) : ℝ :=
  nFull w.Q w.G + bill (gap w.Q.s) w.Q.t0 (slots w.Q) fl.2.1

theorem score_ge (w : Wit) (fl : FreeList) :
    (nFull w.Q w.G:ℝ) + fl.1 ≤ score w fl := add_le_add le_rfl (bill_ge ..)

theorem score_nn (w : Wit) (fl : FreeList) : 0 ≤ score w fl :=
  le_trans (by positivity) (score_ge w fl)

def tilted (rk : RankRule) (c : Case) (w : Wit) : FreeList → ℝ≥0∞ :=
  priced rk c.P c.H w.Q w.wall w.G w.Fl (fun fl => w.ev fl * E (score w fl))

theorem budget (h : U.WitOk rk w c Cb) :
    Budget c.P w.Q c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks)
      w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) (tilted rk c w) (nSrc w.Q w.G)
      (gap w.Q.s) (nFull w.Q w.G-(debt c w).toReal) (slots w.Q) := by
  intro n ts ev _ _ a
  let f : FreeList := ⟨n,ts,ev⟩
  have p : tilted rk c w f ≤ E (score w f) :=
    (BP.priced_le rk c.P c.H w.Q w.wall w.G w.Fl (fun fl => w.ev fl * E (score w fl)) f).trans (mul_le_of_le_one_left' (h.ev1 _))
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (forced h a)) p).trans ?_
  change E (-(debt c w).toReal) * E (score w f) ≤ _
  rw [← BP.E_add,score]
  exact BP.E_le (le_of_eq (by dsimp only [f];ring))

theorem mass_bound (h : U.WitOk rk w c Cb) (hw : Window M c.P)
    (hb : n3 w.b ≤ 1) (hp : U.PotOkM c.P.ε₀ c.Φ)
    (hd : 256 ≤ w.Q.s) (hs : 1202*speed c.P.τ ≤ w.Q.s) (hΛ : 26 ≤ c.Λ)
    (dl : w.Q.s^(-c.P.δ) ≤ 1) (r1 : 1 ≤ c.r₀) :
    w.mass rk c (fun fl => E (score w fl)) ≤
      E (overhead c.P.τ M * w.Q.s^3 - (debt c w).toReal) := by
  obtain ⟨hc,eq⟩ := h.cube
  have hl : 1 ≤ w.Q.len := by rw [hc.2.2.2];linarith
  have hg : 0 ≤ c.g := (U.gOf_nn c.Hact).1
  have t := c.P.hτ
  have a := kernel_pin hw hg hb (phi_boundF hp hw.nn hl w.ext w.G.marks)
    (gap_pos (by linarith)) (mul_pos (speed_pos t) (sq_pos_of_pos (by linarith)))
    (slot_small hc (by linarith) t hs) (damping hc hd hb _) (budget h)
  have ch := h.ch
  have hf := h.flags
  rw [← eq] at ch hf
  have pr := price_ge h.graph.toGraphOk hb hΛ dl ch
  have rwrd := reward_le r1 dl hf
  unfold Wit.mass Zw ZG
  change E (-price w.Q w.G + reward w.Fl) * (er (c.g ^ nSrc w.Q w.G * Real.exp (edgeX w.Q 1 w.G fun _ => w.b)) * _) ≤ _
  rw [ENNReal.ofReal_mul (pow_nonneg hg (nSrc w.Q w.G)),mul_comm (er (_ ^ nSrc w.Q w.G)),
    mul_assoc]
  refine (mul_le_mul_left' (mul_le_mul_left' a _) _).trans ?_
  change E (-price w.Q w.G + reward w.Fl) * (E (edgeX w.Q 1 w.G fun _ => w.b) * E _) ≤ _
  rw [← BP.E_add,← BP.E_add]
  exact BP.E_le (by linarith only [pr,rwrd,over hc hd c.P M])
#print axioms mass_bound
end FH.FM8
