/-
FH.W13L_Foot. The footprint carrying marks and flags is empty for dummy particles.
(Copy of FH.W13_Foot for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Label
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M}
  {L : Label M 0} {Q : M.Cb} {e : M.Ext} {G : ML M} {ω : M.Hist}
  {r C : ℝ} {n : ℕ} {q : Tr M n} {i : Fin n}

open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ
  correctionJ newPotJ resJ earlier)
open FH.B86A (liftA)
variable {W : InnerJ α M} {P : PotJ α U} {H : LabelJ α L} {F : Fam M 0}

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok)
  (hE : FH.R6.CN.El mG ok agree c R₀ j L)
local notation "R" => c.Rj R₀ j
open FH.C86Z (CubeReady ListReady TrialReady StepReady)

open FH.C86Z (particleJ clusterJ failedJ trueResJ dumResJ newFamJ)
open FH.B86A (cost need fee)
variable {b s E : ℝ} {u D : ℕ} {f : FamJ α F}

def orig (p : Particle F u) := if p.tru = true then p.lab.S else ∅

theorem part_valid (hok : OkC ok) (hf : ∀ a, Legal ok (f.lab a))
    (p : Particle F u) {θ : (p.asLabel U F r u b).Θ₀}
    {t : (p.asLabel U F r u b).Smp}
    (hn : (particleJ W P f r u b p).val ω G θ t ≠ 0) :
    let L := p.asLabel U F r u b
    ok (orig p) (L.marks θ) ∧ MSep M (L.marks θ) L.x L.r := by
  cases p with
  | inl a => exact hf a _ _ _ _ hn
  | inr a => exact ⟨hok.empty,fun i => i.elim⟩

theorem orig_disjoint (cl : CIx F r u) (i k : Fin cl.1.1) (hik : i ≠ k) :
    Disjoint (orig (cl.1.2 i)) (orig (cl.1.2 k)) := by
  unfold orig
  split_ifs with hi hk
  · exact cl.2.2.2 i k hik hi hk
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

theorem orig_inside (st : StartS mG ok agree c R₀ j U F) (p : Particle F u)
    (θ : (p.asLabel U F r u b).Θ₀) :
    ∀ z ∈ (p.asLabel U F r u b).marks θ, M.mcell z ∈ orig p := by
  cases p with
  | inl a => exact (st.lab a).1.inside θ
  | inr a => exact fun z hz => absurd hz (Finset.notMem_empty z)

theorem orig_res (st : StartS mG ok agree c R₀ j U F) (p : Particle F u)
    (i : (p.asLabel U F r u b).nF) :
    M.B ((p.asLabel U F r u b).x i) (16 * (p.asLabel U F r u b).r i) ⊆ orig p := by
  cases p with
  | inl a => exact (st.lab a).1.res i
  | inr a => exact i.elim

theorem orig_marks (st : StartS mG ok agree c R₀ j U F) (cl : CIx F r u)
    (θ : ∀ i, ((cl.1.2 i).asLabel U F r u b).Θ₀) (i k : Fin cl.1.1) (hik : i ≠ k) :
    Disjoint (((cl.1.2 i).asLabel U F r u b).marks (θ i))
      (((cl.1.2 k).asLabel U F r u b).marks (θ k)) :=
  Finset.disjoint_left.mpr fun z hz hz' => Finset.disjoint_left.mp (orig_disjoint cl i k hik)
    (orig_inside st _ (θ i) z hz) (orig_inside st _ (θ k) z hz')

theorem ok_bi (hok : OkC ok) {ι : Type} {X : ι → Finset M.Cell} {Z : ι → ML M}
    (hj : ∀ i k, i ≠ k → Disjoint (X i) (X k)) (hi : ∀ i, ok (X i) (Z i))
    (I : Finset ι) : ok (I.biUnion X) (I.biUnion Z) := by
  induction I using Finset.induction_on with
  | empty => simpa using hok.empty
  | @insert i I h ih =>
    rw [Finset.biUnion_insert,Finset.biUnion_insert]
    refine hok.union _ _ _ _ (Finset.disjoint_left.mpr ?_) (hi i) ih
    intro z hz hz'
    obtain ⟨k,hk,hzk⟩ := Finset.mem_biUnion.mp hz'
    exact Finset.disjoint_left.mp (hj i k (by rintro rfl; contradiction)) hz hzk

#print axioms orig_marks
#print axioms ok_bi
end FH.W13.L
