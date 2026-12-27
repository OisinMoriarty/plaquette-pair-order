/-
TT: copy of FH.CY_HMeas with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Measurability and the retained part of the discrete primitive reference law.
-/
import FH.TT_HFoot
import FH.IX_Orient
import FH.CN_Iso
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

variable {Z : Finset (Sl d × Fin J)} {i : Fin J} {t : ℝ} {P : Params} {κ g : ℝ}

open FH.CN
variable [NeZero d] [NeZero J]

omit [NeZero J] in
theorem split_meas {A : Type} [MeasurableSpace A]
    (c : Fin (J+1)) (f : Fin (n+1) → (Fin n → ℝ) → A) (h : ∀ j, Measurable (f j)) :
    Measurable (fun u => f (splitIndex c u) u) := by
  have m : Measurable (fun z : (Fin n → ℝ) × Fin (n+1) => f z.2 z.1) :=
    measurable_from_prod_countable_left h
  exact m.comp (measurable_id.prodMk (splitIndex_meas c n))

omit [NeZero d] [NeZero J] in
theorem Board.meas (a : Board d) (c : Fin (J+1)) :
    Measurable (a.transport c (b:=b) (ε:=ε) (hor:=hor)) := by
  refine meas_sigma ?_
  rintro ⟨n,v,η⟩
  refine split_meas c (fun j => a.move c j v η) ?_
  intro j
  exact (PC.mk_me 𝐘 ⟨n,a.letters j v,relocate a.site (stk v η j)⟩).comp
    (spin_preserving c j).measurable

def retained (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ)
    (Z : Finset (Sl d × Fin J)) : Set (Ysy b ε hor d).Ω :=
  {ω | Valid true ω ∧ foot 1 J ω = Z ∧ Periodic J ω.2}

omit [NeZero d] [NeZero J] in
theorem retained_meas :
    MeasurableSet (retained b ε hor d J Z) := by
  have hm : MeasurableSet {ω : 𝐘.Ω | Periodic J ω.2} :=
    MeasurableSpace.measurableSet_iInf.2 fun c => periodic_meas J c.1
  have e : retained b ε hor d J Z =
      {ω : 𝐘.Ω | Valid true ω ∧ foot 1 J ω = Z} ∩ {ω : 𝐘.Ω | Periodic J ω.2} := by
    ext ω; simp only [retained,Set.mem_setOf_eq,Set.mem_inter_iff,and_assoc]
  rw [e]
  exact (PC.foot_meas (Y:=𝐘) J Z).inter hm

omit [NeZero d] [NeZero J] in
theorem retained_ae :
    ∀ᵐ ω ∂PC.refZ b ε hor d J Z, ω ∈ retained b ε hor d J Z := by
  unfold PC.refZ
  rw [mul_one]
  have hp : ∀ᵐ ω ∂(𝐘.ref J), Periodic J ω.2 := by
    rw [Sys.ref,Measure.ae_sum_iff]
    intro l
    rw [(PA.emb_mk l).ae_map_iff]
    have ht : ∀ᵐ u : Fin l.1 → ℝ, ∀ i, Between (u i) := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun z => ?_
      rw [ae_iff]
      simpa using Measure.pi_hyperplane (fun _ : Fin l.1 => (volume : Measure ℝ)) i (z:ℝ)
    filter_upwards [ae_restrict_mem (simp_meas _ _),ae_restrict_of_ae ht] with u hu hv
    exact ⟨hu,hv⟩
  filter_upwards [ae_restrict_mem (PC.foot_meas _ _),ae_restrict_of_ae hp] with ω hw hh
  exact ⟨hw.1,hw.2,hh⟩

#print axioms Board.meas
#print axioms retained_ae
end FH.CY.GT
