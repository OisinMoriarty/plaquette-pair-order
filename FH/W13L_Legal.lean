/-
FH.W13L_Legal. Preservation of the required marked support even when the scalar vanishes.
(Copy of FH.W13_Legal for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Foot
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

include hM hc th st hok
theorem orig_sub (p : Particle F (2^j)) :
    orig p ⊆ tS R (2^j) p.lab := by
  cases p with
  | inl a =>
    change (F.lab a).S ⊆ tS R (2^j) (F.lab a)
    unfold tS
    split
    · exact FH.R6.CN.S32 hM hc th hok st ‹_›
    · exact Finset.Subset.refl _
  | inr _ => exact Finset.empty_subset _

set_option maxHeartbeats 1000000 in
theorem cluster_legal (hf : ∀ a, Legal ok (f.lab a)) (cl : CIx F R (2^j)) :
    Legal ok (clusterJ W P f R (2^j) b cl) := by
  intro ω G θ t hz
  let p := cl.1.2
  let X := fun i => orig (p i)
  let L := fun i => (p i).asLabel U F R (2^j) b
  let Z := fun i => (L i).marks (θ i)
  have nx (i : Fin cl.1.1) : (particleJ W P f R (2^j) b (p i)).val ω G
      (θ i) (fun k => t ⟨i,k⟩) ≠ 0 := by
    intro h0
    apply hz
    change Jet.base (cl.1.1.factorial:ℂ)⁻¹ *
      ∏ i, (particleJ W P f R (2^j) b (p i)).val ω G (θ i) (fun k => t ⟨i,k⟩) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0,mul_zero]
  have o (i : Fin cl.1.1) : ok (X i) (Z i) ∧ MSep M (Z i) (L i).x (L i).r :=
    part_valid hok hf (p i) (nx i)
  constructor
  · apply hok.mono (Finset.univ.biUnion X) _ (Finset.univ.biUnion Z) _
      (ok_bi hok (orig_disjoint cl) (fun i => (o i).1) Finset.univ)
    intro z hz
    obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨i,hi,orig_sub hM hc th st hok (p i) hzi⟩
  · rintro ⟨i,u⟩ z hz hb
    obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hz
    by_cases he : i = l
    · subst l; exact (o i).2 u z hl hb
    · exact False.elim (Finset.disjoint_left.mp (orig_disjoint cl i l he)
        (orig_res st (p i) (r:=R) (b:=b) u hb)
        (orig_inside st (p l) (r:=R) (b:=b) (θ l) z hl))

#print axioms cluster_legal
end FH.W13.L
