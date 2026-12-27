/- Choose actual positive-weight histories seeing the low-level event. -/
import FH.V22_Probability
import FH.FM8_Eventual
import FH.V22_Coarse
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

open FH.QG.SH.MF.Tr
variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}

variable {T₀ : ℝ}
theorem Run.samples (a : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (hy : FixOk Y) (hm : FH.U.MeasOk rk) (hd : 26 ≤ Df0) :
    ∀ᶠ n in atTop, Sample rk (cs n) (ws n) := by
  filter_upwards [FM8.control_ev hy hd a.positive a.normal] with n t
  exact sample hm (a.normal.sq.old.pri n).c11 (a.normal.evm n) t

def high (rk : RankRule) (c : Case) (w : Wit) (f : Flag) (j : ℕ) (fl : FreeList) :=
  f.cnd.avg (front rk c j (w.h fl))

theorem high_bound (hf : ExtraOkv c w.Q T₀ f) (hd : 0 < c.D)
    (rk : RankRule) (j : ℕ) (fl : FreeList) :
    high rk c w f j fl ≤ 1 := by
  have p : 0 < f.r := by
    by_contra! d
    have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(c.P.K:ℝ)^2 by positivity) d
    linarith [hf.2.2.2.2]
  refine (avg_mono f.cnd (g:=fun _ => 1) ?_).trans_eq
    (avg_const _ p (by norm_num [Flag.cnd]) hf.1 _)
  intro V
  unfold front;split <;> simp

theorem one_pick (h : Sample rk c w) (hf : ExtraOkv c w.Q T₀ f) (hd : 0 < c.D)
    (u : er (1/8) < w.EC rk c f.cnd (front rk c j))
    {A R : FreeList → Prop} (hp : Risk h.mean A (1/32)) (hr : Risk h.mean R (1/32)) :
    ∃ fl, h.mean.live fl ∧ (A fl ∧ R fl) ∧ er (1/16) < high rk c w f j fl := by
  refine (hp.join hr).pick (fun fl _ => high_bound hf hd rk j fl) (by norm_num) ?_
  rw [h.eq,show (1:ℝ)/16+(1/32+1/32) = 1/8 by norm_num]
  exact u

#print axioms Run.samples
#print axioms one_pick
end FH.V22
