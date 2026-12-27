/-
The volume-pressure input reduces to one deterministic estimate on each adaptive grid. The measurable representative is the sampled observable with exact corrections, evaluated on regular paths by physical_eq.
-/
import FH.DT_Plan
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

def lawX (P : Params) (t : ℝ) (q : Prism i) (c : Colors i) (α : boxRoots m L i c → ℝ)
    (h : THist) := ∑ z, α z * physical P m L t q c h z
def lawY (P : Params) (t : ℝ) (q : Prism i) (c : Colors i) (α : boxRoots m L i c → ℝ)
    (h : THist) := ∑ z, α z * avgPr P m L t q c h z

theorem lawY_read (P : Params) (t : ℝ) (q : Prism i) (c : Colors i)
    (α : boxRoots m L i c → ℝ) : Partition.Read (lawY P t q c α) := by
  intro w n ev
  unfold lawY avgPr
  exact Finset.measurable_sum _ fun z _ =>
    measurable_const.mul (read_avg P m L t q z w n ev)

def TestGrid (P : Params) (j : ℕ) (t : ℝ) (q : Prism i) (c : Colors i)
    (α : boxRoots m L i c → ℝ) : Prop :=
  Partition.Probe P m (exceptions m L t) (tree m L j t q c) Pad.box (tilt q c t α)
    500 (2000 * areaW m L j t q c P.σ) (lawX P t q c α)

theorem lawY_probe (hd : b₀ ∣ m) (a : Frame m L i t (dt m L))
    (u : TestGrid P j t q c α) :
    Partition.Probe P m (exceptions m L t) (tree m L j t q c) Pad.box (tilt q c t α)
      500 (2000 * areaW m L j t q c P.σ) (lawY P t q c α) := by
  intro h reg ne
  have w := u h reg ne
  unfold lawX at w
  rw [physical_eq hd reg a.shift (clear_cuts ne) P q c] at w
  exact w

variable {H qv e str : ℝ} {z₀ : State} {Φp : State → ℕ → FHG.MPot}

set_option maxHeartbeats 500000 in
theorem respond (hd : b₀ ∣ m) (hm : 2 ≤ m) (su : Supply z₀ m (Φp z₀ m) str H qv e)
    (h0 : 0 ≤ str) (hσ : 0 < z₀.P.σ) (hq : 0 ≤ qv) (he : 0 ≤ e)
    (lo : 8 ≤ i) (hi : i ≤ Nat.log 2 m) (a : Frame m L i t (dt m L))
    (hα : ∀ z, |α z| ≤ 1) (u : ∀ j, TestGrid z₀.P j t q c α) :
    ZperF z₀.P (tor Φp z₀) m 0 (fun h => er (Real.exp (lawX z₀.P t q c α h))) ≤
    er (Real.exp (z₀.P.p*(m:ℝ)^3 + cvol z₀.P.τ H e z₀.P.σ * Net.fee z₀.P m i +
      kvol z₀.P.τ H qv e * quad i α)) := by
  obtain ⟨j,reg,area⟩ := plan hσ lo hi a hα q
  have w := probe_pressure hd hm h0 (tree_div (L:=L) hm j t q c) su hσ
    (fun p hp => domains hp) (fun p hp => tilt_le a reg hp)
    (lawY_probe hd a (u j)) (lawY_read z₀.P t q c α)
  refine le_trans ?_ (w.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (price hσ hi a hq he area))))
  refine zf_clear hd (NeZero.pos m) L t ?_
  intro h r ne
  unfold lawX lawY
  rw [physical_eq hd r a.shift ne]

theorem volume_of_grid (hd : b₀ ∣ m) (hm : 2 ≤ m) (su : Supply z₀ m (Φp z₀ m) str H qv e)
    (h0 : 0 ≤ str) (hσ : 0 < z₀.P.σ) (hq : 0 ≤ qv) (he : 0 ≤ e)
    (lo : 8 ≤ i) (hi : i ≤ Nat.log 2 m) (a : t ∈ Set.Ico 0 (dt m (binsT m)))
    (u : ∀ q : Prism i, ∀ c : Colors i, ∀ α : boxRoots m (binsT m) i c → ℝ,
      (∀ z, |α z| ≤ 1) → ∀ j, TestGrid z₀.P j t q c α) :
    VolumePressure z₀.P (tor Φp z₀) m i (cvol z₀.P.τ H e z₀.P.σ) (kvol z₀.P.τ H qv e) t := by
  intro q c α hα
  have w := respond hd hm su h0 hσ hq he lo hi (temporal_frame hi a) hα (u q c α hα)
  unfold quad at w
  rw [← mul_assoc (kvol _ _ _ _)] at w
  exact w

end Oct
end FH.DT
#print axioms FH.DT.Oct.volume_of_grid

