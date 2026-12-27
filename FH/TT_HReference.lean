/-
TT: copy of FH.CY_HReference with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Clock and vertex transport preserves the restricted primitive reference law exactly.
-/
import FH.TT_HDiscrete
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

theorem reference_sum {F : (Ysy b ε hor d).Ω → ℝ≥0∞} (hf : Measurable F) (J : ℕ) :
    (∫⁻ ω, F ω ∂𝐘.ref J) = ∑' n, ∑' z : Labels b ε hor d n,
      ∫⁻ u in Simp n J, F (enter z u) := by
  rw [Sys.ref,lintegral_sum_measure,ENNReal.tsum_sigma']
  refine tsum_congr fun n => tsum_congr fun z => ?_
  exact lintegral_map hf (PC.mk_me 𝐘 ⟨n,z⟩)

theorem reference_integral (hD : D.Good) (a : Board d) (c : Fin (J+1))
    {F G : (Ysy b ε hor d).Ω → ℝ≥0∞}
    (mf : Measurable F) (mg : Measurable G)
    (hf : ∀ ω, F ω ≠ 0 → Valid true ω) (hg : ∀ ν, G ν ≠ 0 → Valid true ν)
    (he : ∀ ω ν, Orbit a c ω ν → F ω = G ν) :
    (∫⁻ ω, F ω ∂𝐘.ref J) = ∫⁻ ν, G ν ∂𝐘.ref J := by
  rw [reference_sum mf,reference_sum mg]
  refine tsum_congr fun n => simplex_labels c
    (fun z : Labels b ε hor d n => F ∘ enter z)
    (fun z : Labels b ε hor d n => G ∘ enter z)
    (fun z => mf.comp (PC.mk_me 𝐘 ⟨n,z⟩)) (fun z => mg.comp (PC.mk_me 𝐘 ⟨n,z⟩)) ?_
  exact fun _ _ hs => label_sum hD a hs hf hg he

theorem Board.ref_map (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (Z : Finset (Sl d × Fin J)) :
    (PC.refZ b ε hor d J Z).map (a.transport c) = PC.refZ b ε hor d J (a.image c Z) := by
  ext E hE
  have hf := a.meas (b:=b) (ε:=ε) (hor:=hor) c
  unfold PC.refZ
  rw [mul_one,Measure.map_apply hf hE,Measure.restrict_apply (hf hE),Measure.restrict_apply hE,
    ← lintegral_indicator_one ((hf hE).inter (PC.foot_meas _ _)),
    ← lintegral_indicator_one (hE.inter (PC.foot_meas _ _))]
  refine reference_integral hD a c
    (measurable_const.indicator ((hf hE).inter (PC.foot_meas _ _)))
    (measurable_const.indicator (hE.inter (PC.foot_meas _ _))) ?_ ?_ ?_
  · exact fun _ hn => (Set.mem_of_indicator_ne_zero hn).2.1
  · exact fun _ hn => (Set.mem_of_indicator_ne_zero hn).2.1
  intro ω ν h
  simp only [Set.indicator,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,
    h.eq,h.hw,h.valid hD,true_and,h.footprint hD]
  have hi : Function.Injective (a.image c) :=
    Function.LeftInverse.injective (g:=a.rev.image (other c)) (Board.image_back a c)
  simp only [hi.eq_iff,Pi.one_apply]

#print axioms Board.ref_map
end FH.CY.GT
