/- Evaluating the pressure sum on the exact cells. The altered cells have zero field and q(0)=0. -/
import FH.V22_History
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

def qSum (q : Vec → ℝ) (j : ℕ) (a : Ix → Vec) := ∑ i ∈ cells (last j), q (a i)
def qAvg (q : Vec → ℝ) (j : ℕ) (a : Ix → Vec) := qSum q j a / ((2:ℝ)^j)^3
def cellVol (d : ℝ) := (Lof d : ℝ)^2 * d

theorem qzero (h : QOk q cq Cq) : q 0 = 0 := by
  have a := h.2.2 0
  simp [n3] at a
  exact le_antisymm a.2 a.1

theorem qSum_nn (h : QOk q cq Cq) (j : ℕ) (a : Ix → Vec) : 0 ≤ qSum q j a :=
  Finset.sum_nonneg fun _ _ => (mul_nonneg h.1.le (sq_nonneg _)).trans (h.2.2 _).1

theorem rate_eq (hq : QOk q cq Cq) (v : Valid Z j a)
    (f : Fits Q (dyadic c j) (last j)) (ε : ℝ) :
    rate c Q a q j ε = toll c.P * (Q.vol/(3*dyadic c j/4)) +
      (c.P.p * Q.vol + (primary c)^2 * cellVol (dyadic c j) * qSum q j a +
        (primary c)^2 * Q.vol * ε) := by
  let d := dyadic c j
  have p (i : Ix) (hi : i ∈ cells (last j)) :
      localRate c (cell Q d (last j) i) (a i) q ε =
      c.P.p * (cell Q d (last j) i).vol + (primary c)^2 * cellVol d * q (a i) +
      (primary c)^2 * ε * (cell Q d (last j) i).vol := by
    unfold localRate
    by_cases r : inside (last j) i
    · have e : (cell Q d (last j) i).vol = cellVol d := by
        simp only [Box.vol,cell,if_pos f.size.pos,zwidth,if_neg r.1.ne,if_neg r.2.ne,
          cellVol,sq,d]
      rw [e];ring
    rw [(v i hi).2 r,qzero hq]
    ring
  have t := f.division.some.dv.vol
  rw [rate,Finset.sum_congr rfl p,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,t,qSum]
  ring

#print axioms rate_eq
end FH.V22
