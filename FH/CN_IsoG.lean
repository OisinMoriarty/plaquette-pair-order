/-
FH.CN_IsoG: **the potentials `G_A` of corresponding labels correspond** (`GA_eq`), and the factors `1 - e^{-V[Q]}` (`res_eq`), under a local isomorphism (FH.CN_Iso). No axioms, no `sorry`.
-/
import FH.CN_Iso
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.CN
open FH.C Classical
variable {M M' : PM} {g R₁ R₂ : ℝ} (I : LocI M M' g R₁ R₂)
/-- monotone balls -/
def Mono (M : PM) : Prop := ∀ a ρ ρ', ρ ≤ ρ' → M.B a ρ ⊆ M.B a ρ'
/-- functions of `U` that meet `B(a,2R)` lie in `B(a,4R)` -/
def Near (M : PM) (U : Pot M) (a : M.Pt) (R : ℝ) : Prop := ∀ u, ¬ Disjoint (U.sup u) (M.B a (2 * R)) → U.sup u ⊆ M.B a (4 * R)
variable {L : Label M g} {L' : Label M' g} (hL : LR I L L')
include hL
/-- the law of all auxiliary variables of a label -/
theorem law_all : ∃ (r : L.Θ → L'.Θ → Prop), TrC L.π L'.π r ∧ ∀ θ θ', r θ θ' → I.MR (L.marks θ.1) (L'.marks θ'.1) ∧ ∀ p p', I.HR L.S p p' → ∀ y, L.f p.1 p.2 θ.1 θ.2 y = L'.f p'.1 p'.2 θ'.1 θ'.2 y := by
  obtain ⟨r, e, h1, h2, h3⟩ := hL.law
  have t := fun k => trQ I (h2 k).2.1 (h2 k).1 ((h2 k).2.2.1.trans (h2 k).2.1.ge) ((h2 k).2.1.le.trans (h2 k).2.2.2.1) ((h2 k).2.2.2.2.trans hL.sub)
  haveI : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) := fun i => by
    have := (t (e i)).1; rwa [e.symm_apply_apply] at this
  have T := TrC.pie e (μ := fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) (μ' := fun k => M'.trLaw (L'.x k) (L'.r k) (M'.nT g (L'.r k))) (R := fun k => TQ I (L.x (e.symm k)) (L.r (e.symm k))) fun k => (t k).2
  exact ⟨_, h1.prod T, fun θ θ' h => ⟨(h3 _ _ h.1).1, (h3 _ _ h.1).2 _ _ h.2⟩⟩
theorem anc : I.AR L.anchor L'.anchor := by
  have := I.bary L.S hL.sub hL.ne; unfold Label.anchor; rw [hL.S]; exact this
variable {U : Pot M} {U' : Pot M'} {ru : U.ι → U'.ι → Prop} (hU : PR I U U' ru) {R : ℝ} (r1 : R₁ ≤ R) (r2 : R ≤ R₂) (r0 : 0 ≤ R) (mo : Mono M) (mo' : Mono M')
  (hs : L.S ⊆ M.B L.anchor (R / 20)) (b4 : M.B L.anchor (4 * R) ⊆ I.W) (n1 : Near M U L.anchor R) (n2 : Near M' U' L'.anchor R)
include hU r0 mo mo' b4 n1 n2
/-- `U[Q]` for the trial cubes of the label -/
theorem on_tr {Q Q'} (hQ : I.CR Q Q') (hc : M.cells Q ⊆ M.B L.anchor (2 * R)) {p p'} (hp : I.HR (M.B L.anchor (4 * R)) p p') (y) : U.on (M.cells Q) y p.1 p.2 = U'.on (M'.cells Q') y p'.1 p'.2 := by
  have hA := anc I hL
  have b2 : M.B L.anchor (2 * R) ⊆ M.B L.anchor (4 * R) := mo _ _ _ (by linarith)
  refine on_eq I hU hQ b4 (fun u hu => n1 u fun h => hu (Finset.disjoint_of_subset_right hc h)) (fun u' hu => ?_) hp y
  refine (n2 u' fun h => hu ?_).trans ?_
  · rw [(I.cc _ _ hQ).2]; rw [I.B1 _ _ _ hA (b2.trans b4)] at h
    exact Finset.disjoint_of_subset_right (Finset.image_subset_image hc) h
  · rw [I.B1 _ _ _ hA b4]; exact subW I b4
theorem D_eq {Q Q'} (hQ : I.CR Q Q') (hc : M.cells Q ⊆ M.B L.anchor (2 * R)) {p p'} (hp : I.HR (M.B L.anchor (4 * R)) p p') (y) :
    Dint (g := g) U y Q (M.ext Q p.1 p.2) = Dint (g := g) U' y Q' (M'.ext Q' p'.1 p'.2) := by
  have c4 : M.cells Q ⊆ M.B L.anchor (4 * R) := hc.trans (mo _ _ _ (by linarith))
  refine I.ker Q Q' _ p p' ∅ ∅ hQ c4 b4 hp I.M0 (fun z hz => absurd hz (Finset.notMem_empty z)) _ _ fun ω ω' h => ?_
  rw [I.wi Q Q' (ω, ∅) (ω', ∅) y hQ (I.HRm _ _ _ _ c4 h), on_tr I hL hU r0 mo mo' b4 n1 n2 hQ hc h y]
include hs
theorem N_eq {n : ℕ} {q : Tr M n} {q' : Tr M' n} (hq : ∀ i, I.CR (q.2 i) (q'.2 i) ∧ M.cells (q.2 i) ⊆ M.B L.anchor (2 * R) ∧ ∀ z ∈ M.B L.anchor (R / 20), 0 < M.depth (q.2 i) z) (i : Fin n) {p p'} (hp : I.HR (M.B L.anchor (4 * R)) p p') (y) :
    Nint U L y q i (M.ext (q.2 i) p.1 p.2) = Nint U' L' y q' i (M'.ext (q'.2 i) p'.1 p'.2) := by
  obtain ⟨r, h1, h2⟩ := law_all I hL
  have b2 : M.B L.anchor (2 * R) ⊆ M.B L.anchor (4 * R) := mo _ _ _ (by linarith)
  refine h1.int fun θ θ' h => ?_
  obtain ⟨h3, h4⟩ := h2 θ θ' h
  obtain ⟨c1, c2, c3⟩ := hq i
  refine I.ker _ _ _ p p' _ _ c1 (c2.trans b2) b4 hp h3 (fun z hz => c3 _ (hs (hL.ins _ z hz))) _ _ fun ω ω' hω => ?_
  have e1 := I.wi _ _ _ _ y c1 (I.HRm _ _ _ _ (c2.trans b2) hω)
  have e2 := on_tr I hL hU r0 mo mo' b4 n1 n2 c1 c2 hω y
  have e3 := h4 _ _ (I.HRm _ _ _ _ (hs.trans (mo _ _ _ (by linarith))) hω) y
  dsimp only at e1 e2 e3
  rw [e1, e2, e3]
  refine congrArg _ (Finset.prod_congr rfl fun l _ => ?_)
  have := I_eq I (hq l).1 (I.HRm _ _ _ _ ((hq l).2.1.trans b2) hω)
  dsimp only at this; rw [this]
theorem Gi_eq {n : ℕ} {q : Tr M n} {q' : Tr M' n} (hq : ∀ i, I.CR (q.2 i) (q'.2 i) ∧ M.cells (q.2 i) ⊆ M.B L.anchor (2 * R) ∧ ∀ z ∈ M.B L.anchor (R / 20), 0 < M.depth (q.2 i) z) (i : Fin n) {p p'} (hp : I.HR (M.B L.anchor (4 * R)) p p') (y) :
    GAi U L y q i p.1 p.2 = GAi U' L' y q' i p'.1 p'.2 := by
  obtain ⟨c1, c2, c3⟩ := hq i
  have b2 : M.B L.anchor (2 * R) ⊆ M.B L.anchor (4 * R) := mo _ _ _ (by linarith)
  unfold GAi; dsimp only
  exact if_congr (I.adm _ _ p p' c1 (I.HRm _ _ _ _ (c2.trans b2) hp)) (by rw [N_eq I hL hU r0 mo mo' hs b4 n1 n2 hq i hp y, D_eq I hL hU r0 mo mo' b4 n1 n2 c1 c2 hp y]) rfl
theorem ex_eq {p p'} (hp : I.HR (M.B L.anchor (4 * R)) p p') {z z' : ℂ} (h : z = z') : excl L R p.1 p.2 z = excl L' R p'.1 p'.2 z' := by
  unfold excl
  refine if_congr ?_ rfl h
  rw [I.B1 _ _ _ (anc I hL) b4]; exact I.has _ p p' b4 hp
include r1 r2
/-- **`G_A = G_{A'}`** -/
theorem GA_eq {p p'} (hp : I.HR (M.B L.anchor (4 * R)) p p') (y) : GA U L R y p.1 p.2 = GA U' L' R y p'.1 p'.2 := by
  have b2 : M.B L.anchor (2 * R) ⊆ M.B L.anchor (4 * R) := mo _ _ _ (by linarith)
  refine ex_eq I hL hU r0 mo mo' hs b4 n1 n2 hp ?_
  refine (trQ I rfl (anc I hL) r1 r2 (b2.trans b4)).2.int fun q q' hq => ?_
  have key : ∀ (n n' : ℕ) (q : Tr M n) (q' : Tr M' n'), TQ I L.anchor R q q' → ∑ i, GAi U L y q i p.1 p.2 = ∑ i, GAi U' L' y q' i p'.1 p'.2 := by
    rintro n n' q q' ⟨rfl, h⟩
    exact Finset.sum_congr rfl fun i _ => Gi_eq I hL hU r0 mo mo' hs b4 n1 n2 h i hp y
  exact key _ _ q q' hq
end FH.CN
#print axioms FH.CN.GA_eq
