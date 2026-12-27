/-
FH.E9_Move. Translations of functions, weak gradients, and solenoidal fields.
-/
import FH.E9_Window
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}

theorem box_translate (x v : V) (s : ℝ) :
    MeasurePreserving (fun y => y+v) (volume.restrict (Qs s x))
      (volume.restrict (Qs s (x+v))) := by
  have b := (measurePreserving_add_right volume v).restrict_preimage (meas_Qs s (x+v))
  have e : (fun y => y+v) ⁻¹' Qs s (x+v) = Qs s x := by
    ext y
    simp only [Set.mem_preimage, box_mem,dist_add_right]
  rw [e] at b
  exact b

theorem translate_int (f : V → ℝ) (x v : V) (s : ℝ) :
    (∫ y in Qs s x, f (y+v)) = ∫ y in Qs s (x+v), f y :=
  (box_translate x v s).integral_comp (Homeomorph.addRight v).measurableEmbedding f

theorem _root_.FHE.L2s.translate (h : L2s (Qs s (x+v)) f) :
    L2s (Qs s x) (fun y => f (y+v)) :=
  L2s.of_sq (h.1.comp (measurable_id.add measurable_const))
    (((box_translate x v s).integrable_comp_emb
      (Homeomorph.addRight v).measurableEmbedding (g:=fun y => f y ^ 2)).mpr h.isq)

theorem _root_.FHE.L2v.translate (h : L2v (Qs s (x+v)) P) :
    L2v (Qs s x) (fun y => P (y+v)) := by_comp fun i => (h.comp i).translate

theorem _root_.FHE.Test.translate (h : Test (Qs s x) f) (v : V) :
    Test (Qs s (x+v)) (fun y => f (y-v)) := by
  refine ⟨h.1.comp (contDiff_id.sub contDiff_const),?_,?_⟩
  · simp only [sub_eq_add_neg]
    exact
      h.2.1.comp_homeomorph (Homeomorph.addRight (-v))
  · have sub : tsupport (fun y => f (y-v)) ⊆ (fun y => y-v) ⁻¹' tsupport f :=
      closure_minimal (fun _ hy => subset_tsupport _ hy)
        ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
    intro y hy
    have k : y-v ∈ Qs s x := h.2.2 (sub hy)
    rw [box_mem,dist_eq_norm] at k ⊢
    rwa [← sub_sub,sub_right_comm]

theorem grad_move (h : Smooth f) (v y : V) :
    grad (fun z => f (z-v)) (y+v) = grad f y := by
  let T := fun z => z-v
  have b := ((h.differentiable (by simp)) (T (y+v))).hasFDerivAt.comp
    (y+v) ((hasFDerivAt_id (𝕜:=ℝ) (y+v)).sub_const v)
  funext i
  change fderiv ℝ (f ∘ T) (y+v) (Pi.single i 1) = _
  rw [b.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,T,add_sub_cancel_right]
  rfl

theorem _root_.FHE.W12.translate (h : W12 (Qs s (x+v)) u P) :
    W12 (Qs s x) (fun y => u (y+v)) (fun y => P (y+v)) := by
  refine ⟨h.fn.translate,h.gr.translate,?_⟩
  intro f hf i
  have z := h.weak _ (hf.translate v) i
  rw [←translate_int,←translate_int] at z
  simpa only [grad_move hf.1,add_sub_cancel_right] using z

theorem _root_.FHE.DivFree.translate (h : DivFree (Qs s (x+v)) J) :
    DivFree (Qs s x) (fun y => J (y+v)) := by
  intro f hf
  have z := h _ (hf.translate v)
  unfold ip at z ⊢
  rw [←translate_int] at z
  simpa only [grad_move hf.1] using z

theorem move_sub (h : ‖v‖ + s ≤ R) (x : V) : Qs s (x+v) ⊆ Qs R x :=
  box_in (by rwa [dist_eq_norm,add_sub_cancel_left])

theorem _root_.FHE.L2s.move (h : L2s (Qs R x) f) (hv : ‖v‖ + s ≤ R) :
    L2s (Qs s x) (fun y => f (y+v)) := (h.mono (move_sub hv x)).translate

theorem _root_.FHE.L2v.move (h : L2v (Qs R x) P) (hv : ‖v‖ + s ≤ R) :
    L2v (Qs s x) (fun y => P (y+v)) := (h.mono (move_sub hv x)).translate

theorem _root_.FHE.W12.move (h : W12 (Qs R x) u P) (hv : ‖v‖ + s ≤ R) :
    W12 (Qs s x) (fun y => u (y+v)) (fun y => P (y+v)) :=
  (h.mono (meas_Qs R x) (move_sub hv x)).translate

theorem _root_.FHE.DivFree.move (h : DivFree (Qs R x) J) (hv : ‖v‖ + s ≤ R) :
    DivFree (Qs s x) (fun y => J (y+v)) := (h.mono (meas_Qs R x) (move_sub hv x)).translate

#print axioms W12.move
#print axioms DivFree.move
end FHE.Interior
