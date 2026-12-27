/-
FH.Cn17_Support. Comparisons under the witness law may be restricted to valid positive paths with no source pins at infinite cost. The exceptional cap times form a finite set.
-/
import FH.Cn17_Net
import FH.E17_Exclude
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {fl : FreeList} {R : Box} {Cb : ℝ}

structure Support (c : Case) (w : Wit) (fl : FreeList) : Prop where
  ordered : fl.2.1 ∈ simplex w.Q fl.1
  slots : ∀ i, fl.2.1 i ∉ BP.slots w.Q
  ok : BP.Valid w.Q w.wall w.G fl
  pin : c.H = ⊤ → nSrc w.Q w.G = 0 ∧ ∀ i, (fl.2.2 i).isPin = false

theorem positive (hD : 1 < c.D) (hδ : 0 < c.P.δ) (rate : B9 c.P c.D c.H c.Hact)
    (hz : c.g ^ nSrc w.Q w.G ≠ 0)
    (ht : fl.2.1 ∈ simplex w.Q fl.1) (hs : ∀ i, fl.2.1 i ∉ slots w.Q)
    (hw : path c.P w.Q c.g w.b c.Φ w.ext w.wall w.G fl.2.1 fl.2.2 ≠ 0) :
    Support c w fl := by
  obtain ⟨legal,⟨v,run,_⟩,ne⟩ := FH.Fin.weight_ne hw
  refine ⟨ht,hs,⟨legal,⟨v,run⟩⟩,fun h => ?_⟩
  have hc : c.g = 0 := by simp [Case.g,gOf,hact_top rate hD hδ h]
  constructor
  · by_contra e
    exact hz (by rw [hc,zero_pow e])
  intro i
  have a := ne i
  cases hx : fl.2.2 i with
  | move => rfl
  | pin => simp [hx,amplitude,hc] at a

theorem mono_support (hD : 1 < c.D) (hδ : 0 < c.P.δ) (rate : B9 c.P c.D c.H c.Hact)
    {f g : FreeList → ℝ≥0∞} (a : ∀ fl, Support c w fl → f fl ≤ g fl) :
    w.E rk c f ≤ w.E rk c g := by
  unfold Wit.E Wit.mass Zw ZG kernelF
  by_cases z : c.g ^ nSrc w.Q w.G = 0
  · simp [z]
  refine ENNReal.div_le_div_right (mul_le_mul_left' (mul_le_mul_left'
    (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_) _) _) _
  have ct : {y | y ∈ slots w.Q}.Countable := (show {y | y ∈ slots w.Q}.Finite from
    (slots w.Q).finite_toSet).countable
  refine lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas w.Q n)).2
    ((FH.HX.Sh.ne_ae' ct).mono fun ts hts h => ?_))
  by_cases b : weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks)
      w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) ts ev = 0
  · simp only [b,zero_mul,le_refl]
  exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left'
    (a ⟨n,ts,ev⟩ (positive hD hδ rate z h hts b)) _) _) _

#print axioms mono_support
end FH.E17
