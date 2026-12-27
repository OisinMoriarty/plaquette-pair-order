import FH.H22_Near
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
open FH.HX.Cu
local notation "vW" => FH.QG.SH.MF.wire

theorem column_int (u : UnitField b) (P : Params) (w : Word) (l : List Timed)
    (x : Site) (Q : Box) :
    IntegrableOn (fun t => vW P b x t w l) (Set.Ioo Q.t0 Q.t1) := by
  rw [show (fun t => vW P b x t w l) = totalWire P b {x} w l by ext; simp [totalWire]]
  exact u.total_int P w l {x} Q.t0 Q.t1

theorem column (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (P : Params) (w : Word) (l : List Timed) (hx : x ∈ Q.sites) :
    |(∫ t in Q.t0..Q.t1, (((wordAt w l t x).n:ℝ) - P.ν) * wallGrad Q f x t)
      - 3*K*(∫ t in Set.Ioo Q.t0 Q.t1, vW P (display h g).val x t w l)|
      ≤ (2+|P.ν|)*(K*(3/2^j))*Q.len := by
  let A (t : ℝ) := ((wordAt w l t x).n:ℝ) - P.ν
  have ha (t : ℝ) : |A t| ≤ 2+|P.ν| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    cases wordAt w l t x <;> norm_num [Letter.n]
  have hm : Measurable A := Measurable.sub
    (by simpa [count] using word_meas w l {x}) measurable_const
  have iv : IntegrableOn (fun t => A t * wallGrad Q f x t) (Set.Ioo Q.t0 Q.t1) := by
    refine Measure.integrableOn_of_bounded (by simp)
      (hm.mul (grad_cont p Q x).measurable).aestronglyMeasurable (M := (2+|P.ν|)*K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ha t) (g.size _ (position_mem hx ⟨ht.1.le,ht.2.le⟩) 2)
      (abs_nonneg _) (by positivity)
  rw [intervalIntegral.integral_of_le (by unfold Box.t1;linarith [Q.hlen]),
    integral_Ioc_eq_integral_Ioo,←integral_const_mul,
    ← integral_sub iv (((column_int (display h g).val_unit P w l x Q)).const_mul (3*K))]
  rw [←Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by simp)
    (C:=(2+|P.ν|)*(K*(3/2^j))) ?_).trans_eq ?_
  · intro t ht
    rw [Real.norm_eq_abs,FH.QG.SH.MF.wire,←mul_assoc (3*K),mul_comm (3*K*_),←mul_sub,abs_mul]
    exact mul_le_mul (ha t) (field_error h g hx ⟨ht.1.le,ht.2⟩ 2) (abs_nonneg _) (by positivity)
  · rw [Real.volume_real_Ioo,Box.t1,add_sub_cancel_left,max_eq_left Q.hlen.le]

#print axioms column
end FH.H22
