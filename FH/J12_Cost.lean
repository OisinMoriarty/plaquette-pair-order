/- Cost of an error term averaged over translations and the Gibbs law.
   Measurability in the phase is asked only for a majorant. -/
import FH.J12_Plot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {ι : Type} [Fintype ι] {x y : ℝ≥0∞}
  {f g : ι → ℝ → List Ev → ℝ≥0∞}


def Cost (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (f : ι → ℝ → List Ev → ℝ≥0∞) (x : ℝ≥0∞) : Prop :=
  ∃ g : ι → ℝ → ℝ≥0∞,
    (∀ i, Measurable (g i)) ∧
    (∀ i, ∀ t ∈ phases, hist S b Q lam (f i t) ≤ g i t * Zfree S b .open_ Q lam) ∧
    (∑ i, ∫⁻ t in phases, g i t) ≤ Fintype.card ι * x

lemma Cost.mono (hf : Cost S b Q lam f x)
    (le : ∀ i, ∀ t ∈ phases, hist S b Q lam (g i t) ≤ hist S b Q lam (f i t))
    (h : x ≤ y) : Cost S b Q lam g y := by
  obtain ⟨a,ma,bound,s⟩ := hf
  exact ⟨a,ma,fun i t ht => (le i t ht).trans (bound i t ht),s.trans (mul_le_mul_left' h _)⟩

lemma Cost.add (hf : Cost S b Q lam f x) (hg : Cost S b Q lam g y)
    (hs : FH.KQ.Sup S Φ) (m : ∀ i, ∀ t ∈ phases, Meas (f i t)) :
    Cost S b Q lam (fun i t ℓ => f i t ℓ + g i t ℓ) (x+y) := by
  obtain ⟨p,mp,hp,sp⟩ := hf
  obtain ⟨q,mq,hq,sq⟩ := hg
  refine ⟨fun i t => p i t + q i t,fun i => (mp i).add (mq i),?_,?_⟩
  · intro i t ht
    rw [J11.hist_add hs (m _ _ ht),add_mul]
    exact add_le_add (hp i t ht) (hq i t ht)
  · simp_rw [lintegral_add_left (mp _),Finset.sum_add_distrib,mul_add]
    exact add_le_add sp sq

lemma Cost.mul (hf : Cost S b Q lam f x) (y : ℝ≥0∞) (hy : y ≠ ⊤) :
    Cost S b Q lam (fun i t ℓ => y * f i t ℓ) (y*x) := by
  obtain ⟨p,mp,hp,sp⟩ := hf
  refine ⟨fun i t => y * p i t,fun i => measurable_const.mul (mp i),?_,?_⟩
  · intro i t ht
    rw [J11.hist_mul hy,mul_assoc]
    exact mul_le_mul_left' (hp i t ht) _
  · simp_rw [lintegral_const_mul' _ _ hy,← Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_left' sp _

lemma of_bound (h : ∀ i, ∀ t ∈ phases,
    hist S b Q lam (f i t) ≤ x * Zfree S b .open_ Q lam) :
    Cost S b Q lam f x :=
  ⟨fun _ _ => x,fun _ => measurable_const,h,by simp [J10.v1]⟩

lemma Cost.pick [Nonempty ι] (hf : Cost S b Q lam f x) :
    ∃ (i : ι) (p : ℝ → ℝ≥0∞), Measurable p ∧
      (∀ t ∈ phases, hist S b Q lam (f i t) ≤ p t * Zfree S b .open_ Q lam) ∧
      (∫⁻ t in phases, p t) ≤ x := by
  obtain ⟨p,mp,hp,sp⟩ := hf
  suffices ∃ i, (∫⁻ t in phases, p i t) ≤ x by
    obtain ⟨i,hi⟩ := this
    exact ⟨i,p i,mp i,hp i,hi⟩
  by_contra! H
  exact (not_lt_of_ge sp) (by simpa using
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => H i))

end FH.J12
#print axioms FH.J12.Cost.pick
