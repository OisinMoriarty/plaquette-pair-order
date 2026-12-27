import FH.H22_Gap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {a u : Node}
    {C D L M N T K W t s d z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {f : Vec → ℝ} {l : FluxSys} {Z : ℝ}
open FH.V22

def raw (cs : ℕ → Case) (ws : ℕ → Wit) (f : Vec → ℝ) (v : Trial) :=
  rawWall (cs v.1) (ws v.1) (wallProbe (ws v.1).Q f) / M22.stock (cs v.1)

variable (h : Sharp rk Y cs ws es n U Z q (Cost q ℓ l).toReal)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (reg : V22.Regular cs) (y : FixOk Y) (rank : FH.RankOk rk)
    (cn : FH.U.Need_CapsNear rk Y) (x : V22.Trace cs ws l N)
include h r reg y rank cn x

theorem raw_lim (p : FHE.Smooth f) :
    Tendsto (raw cs ws f) (U : Filter Trial) (𝓝 (limitWall l f)) := by
  obtain ⟨K,g⟩ := sloped p
  obtain ⟨L,b⟩ := gradient_nice p
  have w := r.normal.sq.old
  have t := w.top.comp h.selected.top
  have d := ((tendsto_rpow_neg_atTop (speed_pos y)).comp t).const_mul (wallCost Y K L)
  rw [mul_zero] at d
  rw [Metric.tendsto_nhds]
  intro ε P
  have a : 0 < ε/2 := by positivity
  filter_upwards [genuine h.selected r,t.eventually_ge_atTop 256,t.eventually_ge_atTop (Y.P₀.B:ℝ),
    d.eventually (gt_mem_nhds a),
    Metric.tendsto_nhds.mp ((ideal_lim r y reg x p).comp h.selected.top) _ a]
    with v av hv hu hy hz
  have hk : Thick (ws v.1).Q := ⟨av.cube.1,by rw [av.cube.2];exact hv⟩
  have he := av.raw_gap (cn _ _ _ (r.fails v.1)) rank y (w.pri v.1) g p b hk hu (h.amp v.1)
  have s : dist (raw cs ws f v) (ideal (cs v.1) (ws v.1) f) < ε/2 := by
    rw [Real.dist_eq];exact he.trans_lt hy
  exact (dist_triangle _ (ideal (cs v.1) (ws v.1) f) _).trans_lt ((add_lt_add s hz).trans_eq (by ring))

#print axioms raw_lim
end FH.H22
