import FH.S22_Overlap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {hd : 0 < d} {hb : 0 < b}

theorem Over.energy (e : Over Q S o hd a hb x s) (h : H22.Thick Q)
    (j : FHE.L2v (FHE.Qs s x) J) :
    ∑ p ∈ S, FHE.en (patch Q o hd a hb p) J ≤
      ((d:ℝ)*a*b)*FHE.en (FHE.Qs s x) J := by
  let f := fun y => FHE.sq (J y)
  let g := fun p => (patch Q o hd a hb p).indicator f
  have ig (p) (_ : p ∈ S) : IntegrableOn (g p) (FHE.Qs s x) :=
    j.isq.indicator (patch_meas ..)
  have sg (p) (m : p ∈ S) :
      FHE.en (patch Q o hd a hb p) J = ∫ y in FHE.Qs s x, g p y := by
    rw [show g p = (patch Q o hd a hb p).indicator f from rfl,
      setIntegral_indicator (patch_meas ..),Set.inter_eq_self_of_subset_right (e.sub p m)]
    rfl
  have ag (y) : ∑ p ∈ S, g p y ≤ ((d:ℝ)*a*b)*f y := by
    have k : ∑ p ∈ S, g p y = ∑ _p ∈ S.filter (fun p => y ∈ patch Q o hd a hb p), f y := by
      rw [Finset.sum_filter]
      simp only [g,Set.indicator]
    rw [k,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap Q h S o hd a hb y) (FHE.sq_nn _)
  rw [Finset.sum_congr rfl sg,←integral_finset_sum S ig,FHE.en,←integral_const_mul]
  exact integral_mono (integrable_finset_sum S ig) (j.isq.const_mul _) ag

#print axioms Over.energy
end FH.S22
