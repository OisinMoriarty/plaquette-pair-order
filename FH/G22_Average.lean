import FH.G22_Ideal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem avg_key {a : Ix → Vec} {w : Vec → ℝ}
    (h : IntegrableOn w FHE.Q)
    (p : ∀ b : FHE.Cx j, ∀ x ∈ FHE.cell j b, q (a (key j b)) ≤ w x) :
    qAvg q j a ≤ ∫ x in FHE.Q, w x := by
  have eq : ((2:ℝ)^j)^3 = 8^j := by rw [←pow_mul,mul_comm,pow_mul];norm_num
  rw [qAvg,qSum,show cells (last j) = boardN j from rfl,key_sum,eq,Finset.sum_div,
    FHE.int_Q h j]
  refine Finset.sum_le_sum fun b _ => ?_
  have z := FHE.cell_Q j b
  have t := setIntegral_mono_on
    (integrableOn_const (C:=q (a (key j b))) ((measure_mono z).trans_lt FHE.volQ_lt).ne)
    (h.mono_set z) (FHE.meas_oc ..) (p b)
  rwa [setIntegral_const,smul_eq_mul,Measure.real,FHE.cell_oc,FHE.vol_oc,FHE.er,
    ENNReal.toReal_ofReal (by positivity),←div_eq_inv_mul] at t

theorem avg_price {a : Ix → Vec} {w : Vec → ℝ}
    (h : Continuous w) (p : ∀ b : FHE.Cx j, ∀ x ∈ FHE.cell j b, q (a (key j b)) ≤ w x+ε) :
    qAvg q j a ≤ (∫ x in FHE.Q, w x) + ε := by
  have e : IntegrableOn w FHE.Q := (h.continuousOn.integrableOn_compact zone_compact).mono_set Q_in
  have f : IntegrableOn (fun _ => ε) FHE.Q := integrableOn_const FHE.volQ_lt.ne
  have b := avg_key (w:=fun x => w x + ε) (e.add f) p
  rwa [integral_add e f,setIntegral_const,FHE.volQ1,one_smul] at b

#print axioms avg_price
end FH.G22
