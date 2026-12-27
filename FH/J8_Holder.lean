/- Hölder interpolation through the kernel, integral over one record,
   and the finite record sum. Measurability follows from the same marked
   representative that controls the cuts. -/
import FH.HX_WZC
import FH.KQ_Div
import FH.P_Hold
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

open FH.P

def mass (S : State) (b : V3_D) (Q : Box) (F : Finset ℕ) (dat : ℕ → CoreDatum)
    (G : ∀ i, Set (Fin (dat i).n → ℝ)) : ℝ≥0∞ :=
  ∑ i ∈ F, ∫⁻ ts in G i, er ((S.P.τ/2)^(dat i).n) * Zfree S b .open_ Q ((dat i).rcd ts)

lemma tame (d : CoreDatum) : TameA fun ts => (d.rcd ts).timed := by
  simp only [CoreDatum.rcd,Record.timed,List.map_ofFn,Function.comp_def]
  exact TameA.ofFn fun i => ([d.inn i],false)

lemma Z_meas (h : KQ.Sup S Φ) (b : V3_D) (Q : Box) (d : CoreDatum) :
    Measurable fun ts => Zfree S b .open_ Q (d.rcd ts) := by
  simp_rw [KQ.zfree_zo h]
  exact HX.Cu.ker_meas h.2.toPotOkM S.P 0 b Q d.wlo d.whi (tame d)

lemma sum_F (F : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ i ∈ F, f i = ∑' i : F, f i := by
  rw [tsum_fintype]
  exact (Finset.sum_attach F f).symm

variable {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hab : α + β = 1)
include ha hb hab

lemma holderZ (h : KQ.Sup S Φ) (x y : V3_D) (Q : Box) (lam : Record) :
    Zfree S (fun i => α*x i + β*y i) .open_ Q lam ≤
      Zfree S x .open_ Q lam ^ α * Zfree S y .open_ Q lam ^ β := by
  simp_rw [KQ.zfree_zo h]
  unfold FHG.Zo FHG.ZoF FHG.kernelF
  simp only [mul_one]
  have hp := h.2.toPotOkM
  refine hol_sum ha hb hab fun n => hol_sum ha hb hab fun ev => hol_int ha hb hab _
    (weight_meas hp _ _ _ _ _ _ _ _ _) (weight_meas hp _ _ _ _ _ _ _ _ _) fun ts => ?_
  unfold weight; dsimp only
  split_ifs
  · have eq : ∀ c : Fin 3 → ℝ, ∑ i, (α * x i + β * y i) * c i =
        α * ∑ i, x i * c i + β * ∑ i, y i * c i := fun c => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eq]
    exact hol_pt ha hb hab _ _ _ _ _
  · exact zero_le _

lemma holderC (h : KQ.Sup S Φ) (x y : V3_D) (Q : Box) (d : CoreDatum)
    (G : Set (Fin d.n → ℝ)) (r : ℝ) (hr : 0 < r) :
    (∫⁻ ts in G, er r * Zfree S (fun i => α*x i + β*y i) .open_ Q (d.rcd ts)) ≤
      (∫⁻ ts in G, er r * Zfree S x .open_ Q (d.rcd ts))^α *
      (∫⁻ ts in G, er r * Zfree S y .open_ Q (d.rcd ts))^β := by
  refine hol_int ha hb hab _ ((Z_meas h x Q d).const_mul _) ((Z_meas h y Q d).const_mul _)
    fun ts => (mul_le_mul_left' (holderZ ha hb hab h x y Q (d.rcd ts)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm ((er r)^α), ← ENNReal.rpow_add α β (by positivity : er r ≠ 0)
    ENNReal.ofReal_ne_top, hab, ENNReal.rpow_one]

theorem hold (h : KQ.Sup S Φ) (x y : V3_D) (Q : Box) (F : Finset ℕ) (dat : ℕ → CoreDatum)
    (G : ∀ i, Set (Fin (dat i).n → ℝ)) :
    mass S (fun i => α*x i + β*y i) Q F dat G ≤
      mass S x Q F dat G ^ α * mass S y Q F dat G ^ β := by
  have hτ := S.P.hτ
  unfold mass
  rw [sum_F,sum_F,sum_F]
  exact hol_sum ha hb hab fun i => holderC ha hb hab h x y Q (dat i) (G i) _ (by positivity)

end FH.J8
#print axioms FH.J8.hold
