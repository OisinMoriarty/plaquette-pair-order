/-
The two kinds of cells needed around a core. The first uses a single inherited raw wall. The second can use any of the inherited outer walls, including none.
-/
import FH.C8_Link
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
variable {J : Type} [Fintype J] {B : Option J → Box} {M : ℕ} {r : J → (Fin M → ℝ) → Record}
  {Sl : Set (Fin M → ℝ)} {P : Params} {S : State} {Q : Box} {L : ℝ}
  {Pal : Palette} {c : DConst} {Cm Csep d s A T V R : ℝ} {Nc : ℕ}

structure Contact (Pal : Palette) (P : Params) (Csep d A T : ℝ)
    (W : Box) (r : (Fin M → ℝ) → Record) (Sl : Set (Fin M → ℝ))
    (f : Face) (u : Face → ℝ) (Rt : Box) (rt : Record) (Rs : ℝ) : Prop where
  amp : ∀ g ∉ ({f} : Finset Face), |u g| ≤ A
  side : Rt.s = d
  root : RootTests P 1 (1 * P.C₀) P.ζ (d ^ (-(9 * P.σ)) * T) T Rt rt
  ad : CondQ P Rt rt
  ok : ∀ t ∈ Sl, RawFrom P.B Rt rt W (r t) {f} ∧
    (∀ a ∈ (r t).added, ∀ t' ∈ rt.clock, d ^ (-Csep) ≤ |a.t - t'|) ∧
    X.SepC Pal P Csep Rt rt W (r t) {f} ∧ RawBox Pal P P.h₀ W (r t) {f} u ∧
    (∀ T' ∈ allTiles P.B W, T'.f ∈ ({f} : Finset Face) → Bad P P.h₀ W (r t) T' → T'.width W ≤ d ^ P.ζ) ∧
    rawSum P P.h₀ W (r t) {f} ≤ Rs ∧ badVol P P.h₀ W (r t) {f} ≤ d ^ (-(9 * P.σ)) * T

structure Parts (Pal : Palette) (P : Params) (Cm Csep d A T R : ℝ) (B : Option J → Box)
    (r : J → (Fin M → ℝ) → Record) (Sl : Set (Fin M → ℝ)) where
  inh : J → Prop
  f : J → Face
  u : J → Face → ℝ
  Rt : J → Box
  rt : J → Record
  Rw : J → ℝ
  ok : ∀ i, inh i → ∀ t ∈ Sl, InhPorts P Cm A (B (some i)) (r i t)
  raw : ∀ i, ¬ inh i → Contact Pal P Csep d A T (B (some i)) (r i) Sl (f i) (u i) (Rt i) (rt i) (Rw i)
  nonneg : ∀ i, 0 ≤ Rw i
  rsum : ∑ i, Rw i ≤ R

theorem assemble (p : Parts Pal S.P Cm Csep d A T R B r Sl)
    (near : ∀ i, Near c (B (some i)) ∧ (B (some i)).s = s)
    (ne : Sl.Nonempty) (card : Fintype.card J ≤ Nc) (vol : ∑ i, (B (some i)).vol = V) :
    ∃ F : Fill, X.FillOk Pal S.P c Cm Csep S.P.h₀ 1 Nc d s A T V R F ∧
      FillGlue S F L (pay L (value S B r Sl)) := by
  classical
  let U := {i // p.inh i}
  let W := {i // ¬p.inh i}
  let m := Fintype.card U
  let n := Fintype.card W
  let e : (Fin m ⊕ Fin n) ≃ J :=
    ((Fintype.equivFin U).symm.sumCongr (Fintype.equivFin W).symm).trans (Equiv.sumCompl p.inh)
  let u := fun i => e (.inl i)
  let w := fun i => e (.inr i)
  let F : Fill := ⟨M,Sl,0,Fin.elim0,Fin.elim0,Fin.elim0,m,fun i => B (some (u i)),r ∘ u,
    n,fun i => B (some (w i)),r ∘ w,fun i => {p.f (w i)},p.u ∘ w,p.Rt ∘ w,p.rt ∘ w,p.Rw ∘ w⟩
  refine ⟨F,⟨ne,?_,?_,fun i => Fin.elim0 i,?_,?_,?_⟩,
    priced rfl e (fun i => rfl) (fun i => rfl) (fun i => rfl) (fun i => rfl)⟩
  · rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at card
    exact (show 0 + m + n ≤ Nc by omega)
  · rw [← Equiv.sum_comp e (fun i => (B (some i)).vol), Fintype.sum_sum_type] at vol
    haveI : IsEmpty (Fin F.nU) := (inferInstance : IsEmpty (Fin 0))
    rw [Fintype.sum_empty,zero_add]
    exact vol
  · exact fun i => ⟨(near (u i)).1,(near (u i)).2,p.ok (u i) ((Fintype.equivFin U).symm i).property⟩
  · intro i
    have h := p.raw (w i) ((Fintype.equivFin W).symm i).property
    exact ⟨(near (w i)).1,(near (w i)).2,h.amp,Finset.singleton_nonempty _,h.side,h.root,h.ad,h.ok⟩
  · have h := p.rsum
    rw [← e.sum_comp p.Rw, Fintype.sum_sum_type] at h
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => p.nonneg (u i))).trans h
end FH.C8
#print axioms FH.C8.assemble
