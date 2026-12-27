/-
The cluster step must keep the marked current paired with the entire
actual-minus-proxy density. Preserve its cancellation against each full
mark list. No identity is assigned to an individual unit of a vertex.
-/
import FH.C86P_Stages
open MeasureTheory Filter FH.C

noncomputable section
namespace FH.C86P.Cube
open Classical

variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0}
    {F : C.Fam M 0} {A : Coef V E L}

def InternalMarks (M : PM) (G : ML M) : Prop := ∀ z ∈ G, ¬ M.isSrc z

def Contained (L : Label M 0) : Prop :=
  ∀ θ z, z ∈ L.marks θ → M.mcell z ∈ L.S

/-- The marker sum is the jump of the prescribed successful-site units.
It is canceled, for each live source-free label, by the signed defect of
the physical failed-site correction and its own event currents. -/
def Coef.Cancels [Fintype V] [Fintype E] (src dst : E → V)
    (r : M.Mk → Boundary V) (A : Coef V E L) : Prop :=
  ∀ ω G θ s, (A.val ω G θ s).base ≠ 0 → InternalMarks M (L.marks θ) →
    ∀ g u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      defect src dst (A.mark ω G θ s) g u v = -(∑ z ∈ L.marks θ, r z g u v)

variable [Fintype V] [Fintype E] {src dst : E → V} {r : M.Mk → Boundary V}

namespace Layers
variable {S : Layers V E U F} (H : Law M V E) (R : ℝ) (W j : ℕ) (c₀ ε : ℝ)

def Marked (S : Layers V E U F) (src dst : E → V) (r : M.Mk → Boundary V) : Prop :=
  ∀ i, (S.lab i).Cancels src dst r

theorem Marked.part (h : S.Marked src dst r) (hc : ∀ i, Contained (F.lab i))
    (p : Particle F W) :
    (S.part H R W c₀ p).Cancels src dst r ∧ ∀ θ z,
      z ∈ (p.asLabel U F R W c₀).marks θ →
        p.tru = true ∧ M.mcell z ∈ p.lab.S := by
  cases p with
  | inl a => exact ⟨h a, fun θ z hz => ⟨rfl,hc a θ z hz⟩⟩
  | inr a =>
    refine ⟨?_, fun _ z hz => absurd hz (Finset.notMem_empty z)⟩
    intro ω G θ s _ _ g u v _ _ _
    change defect src dst 0 g u v = -(∑ z ∈ (∅ : ML M), r z g u v)
    rw [defect_zero, Finset.sum_empty, neg_zero]

theorem Marked.group (h : S.Marked src dst r) (hc : ∀ i, Contained (F.lab i))
    (a : CIx F R W) : (S.group H R W c₀ a).Cancels src dst r := by
  intro ω G θ s hn hs g u v hu huv hv
  let P : Fin a.1.1 → Label M 0 := fun i => (a.1.2 i).asLabel U F R W c₀
  let Z : Fin a.1.1 → ML M := fun i => (P i).marks (θ i)
  let B := fun i => (S.part H R W c₀ (a.1.2 i)).val ω G (θ i) (fun k => s ⟨i,k⟩)
  let K := fun i => (S.part H R W c₀ (a.1.2 i)).mark ω G (θ i) (fun k => s ⟨i,k⟩)
  have hp := fun i => h.part H R W c₀ hc (a.1.2 i)
  have dis : ∀ i ∈ (Finset.univ : Finset (Fin a.1.1)), ∀ k ∈ (Finset.univ : Finset (Fin a.1.1)),
      i ≠ k → Disjoint (Z i) (Z k) := by
    intro i _ k _ hne
    refine Finset.disjoint_left.mpr ?_
    intro z h1 h2
    have e1 := (hp i).2 _ z h1
    have e2 := (hp k).2 _ z h2
    exact Finset.disjoint_left.mp (a.2.2.2 i k hne e1.1 e2.1) e1.2 e2.2
  have nz (i : Fin a.1.1) : (B i).base ≠ 0 := by
    intro hi
    apply hn
    change (First.fixed (a.1.1.factorial : ℝ)⁻¹ * ∏ i, B i).base = 0
    rw [First.base_mul, First.base_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  change InternalMarks M (Finset.univ.biUnion Z) at hs
  change defectL src dst g u v (∑ i, K i) = -(∑ z ∈ Finset.univ.biUnion Z, r z g u v)
  rw [map_sum, Finset.sum_biUnion dis, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hp i).1 ω G (θ i) (fun k => s ⟨i,k⟩) (nz i)
    (fun z hz => hs z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)) g u v hu huv hv

theorem cancels_fail (hA : A.Cancels src dst r) :
    (fail R W A).Cancels src dst r := by
  intro ω G θ s hn hs
  dsimp only [fail] at hn
  rw [First.base_mul] at hn
  exact hA ω G θ.1 θ.2 (mul_ne_zero_iff.mp hn).1 hs

theorem cancels_realResidual (S : Layers V E U F) (hA : A.Cancels src dst r) :
    (S.realResidual H R W j ε A).Cancels src dst r := by
  intro ω G θ s hn hs
  dsimp only [realResidual] at hn
  rw [First.base_mul] at hn
  exact hA ω G θ.1 s (mul_ne_zero_iff.mp hn).1 hs

theorem cancels_dummyResidual (S : Layers V E U F) (A : Coef V E L) :
    (S.dummyResidual H R W j c₀ ε A).Cancels src dst r := by
  intro ω G θ s _ _ g u v _ _ _
  change defect src dst 0 g u v = -(∑ z ∈ (∅ : ML M), r z g u v)
  rw [defect_zero, Finset.sum_empty, neg_zero]

theorem Marked.step (h : S.Marked src dst r) (hc : ∀ i, Contained (F.lab i)) :
    (S.step H R W j c₀ ε).Marked src dst r := by
  intro a
  rcases a with a | a | ⟨k,a⟩
  · exact h.group H R W c₀ hc a
  · exact h a.1
  · fin_cases k
    · exact cancels_fail R W (h a.1)
    · exact cancels_realResidual H R W j ε S (h a.1)
    · exact cancels_dummyResidual H R W j c₀ ε S (S.lab a.1)

end Layers

theorem run_marked (c : Cst) (R₀ : ℝ) (H : Law M V E) (Z : Marks V E F)
    (h : (run c R₀ H Z 0).Marked src dst r) {J : ℕ}
    (hc : ∀ j < J, ∀ i, Contained ((stage c R₀ F j).2.lab i)) :
    (run c R₀ H Z J).Marked src dst r := by
  induction J with
  | zero => exact h
  | succ j ih =>
    rw [run]
    exact (ih fun i hi => hc i (Nat.lt_succ_of_lt hi)).step _ _ _ _ _ _ (hc j (Nat.lt_succ_self _))

#print axioms Layers.Marked.part
#print axioms Layers.Marked.group
#print axioms Layers.cancels_fail
#print axioms Layers.cancels_realResidual
#print axioms Layers.cancels_dummyResidual
#print axioms Layers.Marked.step
#print axioms run_marked
end FH.C86P.Cube

