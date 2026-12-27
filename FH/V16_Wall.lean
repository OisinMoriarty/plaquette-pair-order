/- Expose the continuous boundary functional constructed inside ER_CmpF.F_E_15_1. -/
import FH.ER_CmpF
import FH.HX_WI
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem wall {l : FH.Tile → ℝ} (hN : 0 ≤ N) (hl : FH.FluxSys.Add l)
    (hd : FH.DualLe l N) :
    ∃ ℓ, Hm ℓ N ∧ Rep (toF l) ℓ ∧ ℓ one = FH.FluxSys.tot l := by
  have hla := (addF l).1 hl
  have ex : ∀ f, Smooth f → ∃ y, Tendsto (fun j => pairJ (toF l) j f) atTop (𝓝 y) ∧ |y| ≤ N * h1 f (grad f) := by
    intro f hf
    obtain ⟨y, h1', h2⟩ := hd _ (sm_up hf)
    have e : (fun x => f (Ps (Ph x))) = f := funext fun x => by rw [Ps_Ph]
    unfold FH.FluxSys.pair at h1'
    simp only [pairF (sm_up hf).continuous] at h1'
    rw [h1_down (sm_up hf)] at h2
    rw [e] at h1' h2
    exact ⟨y, h1', h2⟩
  set L : (V → ℝ) → ℝ := fun f => limUnder atTop fun j => pairJ (toF l) j f
  have hL : ∀ f, Smooth f → Tendsto (fun j => pairJ (toF l) j f) atTop (𝓝 (L f)) := fun f hf => by
    obtain ⟨y, h1', _⟩ := ex f hf; exact tendsto_nhds_limUnder ⟨y, h1'⟩
  have padd : ∀ f g : V → ℝ, Continuous f → Continuous g → ∀ j, pairJ (toF l) j (fun x => f x + g x) = pairJ (toF l) j f + pairJ (toF l) j g := fun f g hf hg j => by
    unfold pairJ; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    unfold tint; rw [integral_add (face_int' hf P.1 (tile_sub P)) (face_int' hg P.1 (tile_sub P))]; ring
  have psm : ∀ (c : ℝ) (f : V → ℝ) (j), pairJ (toF l) j (fun x => c * f x) = c * pairJ (toF l) j f := fun c f j => by
    unfold pairJ; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    unfold tint; rw [integral_const_mul]; ring
  obtain ⟨ℓ, hH, hext⟩ := Hm_ext Sob_proof (L := L) hN
    (fun f g hf hg => tendsto_nhds_unique (hL _ (hf.add' hg)) (by simp only [padd f g hf.continuous hg.continuous]; exact (hL f hf).add (hL g hg)))
    (fun c f hf => tendsto_nhds_unique (hL _ (hf.cmul c)) (by simp only [psm]; exact (hL f hf).const_mul c))
    (fun f hf => by obtain ⟨y, h1', h2⟩ := ex f hf; rwa [tendsto_nhds_unique (hL f hf) h1'])
    (fun η hη => tendsto_nhds_unique (hL η hη.1) (by
      have : (fun j => pairJ (toF l) j η) = fun _ => 0 := funext fun j => Finset.sum_eq_zero fun P _ => by unfold tint; simp [test_face hη]
      rw [this]; exact tendsto_const_nhds))
  have hrep : Rep (toF l) ℓ := fun f hf => by rw [hext f hf]; exact hL f hf
  have hone : ℓ one = FH.FluxSys.tot l := by
    rw [totF]; have h1' := hrep one smooth_one; simp only [pairJ_one hla] at h1'; exact tendsto_nhds_unique h1' tendsto_const_nhds
  exact ⟨ℓ,hH,hrep,hone⟩

theorem e1 (hq : FH.QOk q cq Cq) : E1 q cq Cq := by
  refine ⟨hq.1,⟨convex_univ,fun x _ y _ s t hs ht hst => ?_⟩,
    fun z => by simpa only [n3_sq] using (hq.2.2 z).1,
    fun z => by simpa only [n3_sq] using (hq.2.2 z).2⟩
  have h := hq.2.1 x y s hs (by linarith)
  rw [show 1 - s = t by linarith] at h
  exact h

#print axioms wall
#print axioms e1
end FHE.V16
