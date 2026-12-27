import FH.H22_Jump
import FH.H22_Vertical
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {f : Vec → ℝ}

theorem leg (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (hx : x ∈ Q.sites) (hs : s ∈ Set.Ioo Q.t0 Q.t1) (ht : t ∈ Set.Ioo Q.t0 Q.t1)
    (hd : |t-s| ≤ 2) :
    |wallProbe Q f x t - wallProbe Q f x s -
      3*K*(∫ y in s..t, (display h g).val x y 2)| ≤ K*(6/2^j) := by
  have hp := g.pos
  have e := (display h g).val_unit
  have i : IntervalIntegrable (fun y => (display h g).val x y 2) volume s t :=
    (intervalIntegrable_const (a:=s) (b:=t) (μ:=volume) (c:=(1:ℝ))).mono_fun
      (e.meas _ _).aestronglyMeasurable (Eventually.of_forall fun y => by
        simp only [norm_one,Real.norm_eq_abs]
        exact e.point _ _ _)
  rw [← grad_ftc (V22.Fits.cube h) p,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub ((grad_cont p Q x).intervalIntegrable _ _)
      (i.const_mul _),←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*(3/2^j)) ?_).trans ?_
  · intro y hy
    rw [Real.norm_eq_abs]
    have hy' : y ∈ Set.Ico Q.t0 Q.t1 := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy) with h'|h'
      · exact ⟨hs.1.le.trans h'.1,h'.2.trans_lt ht.2⟩
      · exact ⟨ht.1.le.trans h'.1,h'.2.trans_lt hs.2⟩
    exact field_error h g hx hy' 2
  · exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

#print axioms leg
end FH.H22
