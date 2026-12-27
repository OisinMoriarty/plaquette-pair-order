/-
FH.N8_Wall. For an unmarked kernel the categories attached to actions
are invisible. All matrix units, locations, times, and the input and
output words are kept. The substituted record is used only at an
unrestricted-wall upper estimate.
-/
import FH.U_T1
import FH.SH_Child
noncomputable section
namespace FH.N8
open FH
variable {P : Params} {Q : Box} {lam : Record} {H : ENNReal}

def flat (lam : Record) : Record :=
  {lam with acts := lam.acts.map fun a => {a with kind := .half}}

lemma flat_timed (lam : Record) : (flat lam).timed = lam.timed := by
  simp [flat, Record.timed, Function.comp_def]

theorem flat_adm (h : Adm P H Q lam) : FHG.Unrestr Q (flat lam) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hs,hl,hu,-⟩ := h.1.1 b hb
  refine ⟨rfl,hs,hl,hu,b.f,?_⟩
  change faceDepth Q b.f b.u.x b.t ≤ 16
  cases hk : b.kind with
  | half => rw [FH.QG.SH.half_depth h.1.1 hb hk]; norm_num
  | cap => exact (h.2 b hb hk).trans (by norm_num)
  | added =>
    have hw : b ∈ lam.added := List.mem_filter.mpr ⟨hb, by simp [hk]⟩
    rw [h.1.2.1] at hw
    contradiction

lemma flat_ext {e : FHG.ExtM} (he : FHGR.U.ExtOk e Q lam) : FHGR.U.ExtOk e Q (flat lam) := by
  cases e with
  | open_ => trivial
  | cond h m => exact ⟨⟨he.1.out, he.1.lo⟩, he.2.1, he.2.2⟩

lemma flat_zo (P : Params) (g : ℝ) (x : Fin 3 → ℝ) (Φ : FHG.MPot) (e : FHG.ExtM)
    (Q : Box) (lam : Record) :
    FHG.Zo P g x Φ e Q (flat lam) = FHG.Zo P g x Φ e Q lam := by
  unfold FHG.Zo FHG.ZoF
  rw [flat_timed]
  rfl

#print axioms flat_adm
#print axioms flat_zo
end FH.N8
