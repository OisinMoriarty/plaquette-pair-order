/-
FH.PF_Ins: one coordinate of a term of (C5) taken out (`Te_ins`), and the replacement of one label (`rep1`): if an identity holds for almost all values of the other auxiliary variables, it holds for the terms. No axioms, no `sorry`.
-/
import FH.PF_Zs
import FH.PF_One
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.R5 FH.R6 Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {E : M.Hist → ML M → ℂ} {K : ℝ≥0} {y : Fld} {n : ℕ}
/-- the factor of the others -/
def Ho (o : Fin n → Label M g) (y : Fld) (θ : ∀ j, (o j).Θ) (ω : M.Hist) (G : ML M) : ℂ := ∏ j, (o j).f ω G (θ j).1 (θ j).2 y
def Rm (E : M.Hist → ML M → ℂ) (D : Label M g) (o : Fin n → Label M g) (y : Fld) : ℂ := ∫ θ, t1 (fun ω G => E ω G * Ho o y θ ω G) (unM o θ) D y ∂piM o
def Rint (E : M.Hist → ML M → ℂ) (D : Label M g) (o : Fin n → Label M g) (y : Fld) : Prop := Integrable (fun θ => t1 (fun ω G => E ω G * Ho o y θ ω G) (unM o θ) D y) (piM o)
theorem Te_ins (ev : Ev M mG g) (hE : EO mG g E K) (L : Fin (n + 1) → Label M g) (hL : ∀ i, LO mG agree y (L i)) (i : Fin (n + 1)) :
    Rint E (L i) (fun j => L (i.succAbove j)) y ∧ Te L E y = Rm E (L i) (fun j => L (i.succAbove j)) y := by
  haveI := fun i => (hL i).prob
  have mp := measurePreserving_piFinSuccAbove (fun i => (L i).π) i
  have I := in_int ev hE hL
  let e := MeasurableEquiv.piFinSuccAbove (fun i => (L i).Θ) i
  have I2 : Integrable (fun p => inn L E y (e.symm p)) ((L i).π.prod (piM fun j => L (i.succAbove j))) := (mp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 I
  have e1 : Te L E y = ∫ p, inn L E y (e.symm p) ∂(L i).π.prod (piM fun j => L (i.succAbove j)) := (mp.symm.integral_comp e.symm.measurableEmbedding (inn L E y)).symm
  have ai : ∀ p, e.symm p i = p.1 := fun p => Fin.insertNth_apply_same (α := fun i => (L i).Θ) i p.1 p.2
  have aj : ∀ p j, e.symm p (i.succAbove j) = p.2 j := fun p j => Fin.insertNth_apply_succAbove (α := fun i => (L i).Θ) i p.1 p.2 j
  have un : ∀ p, unM L (e.symm p) = (L i).marks p.1.1 ∪ unM (fun j => L (i.succAbove j)) p.2 := fun p => by
    unfold unM; ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Fin.exists_iff_succAbove i, ai, aj]
  have ie : ∀ p : (L i).Θ × ∀ j, (L (i.succAbove j)).Θ, inn L E y (e.symm p) = ∫ ω, E ω ((L i).marks p.1.1 ∪ unM (fun j => L (i.succAbove j)) p.2) * Ho (fun j => L (i.succAbove j)) y p.2 ω ((L i).marks p.1.1 ∪ unM (fun j => L (i.succAbove j)) p.2) *
      (L i).f ω ((L i).marks p.1.1 ∪ unM (fun j => L (i.succAbove j)) p.2) p.1.1 p.1.2 y ∂M.mu g ((L i).marks p.1.1 ∪ unM (fun j => L (i.succAbove j)) p.2) := fun p => by
    unfold inn; rw [un p]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [Fin.prod_univ_succAbove _ i]
    simp only [ai, aj]
    unfold Ho; ring
  have I3 := I2
  simp only [ie] at I3 e1
  refine ⟨I3.integral_prod_right, ?_⟩
  rw [e1, integral_prod_symm _ I3]; rfl
/-- **replacement of one label** -/
theorem rep1 (ev : Ev M mG g) (hE : EO mG g E K) {C : Type} [Fintype C] (o : Fin (n + 1) → Label M g) (hL : ∀ i, LO mG agree y (o i)) (i : Fin (n + 1)) (D1 D2 : C → Label M g) (h1 : ∀ k, LO mG agree y (D1 k)) (h2 : ∀ k, LO mG agree y (D2 k))
    (h : ∀ᵐ θ ∂piM (fun j => o (i.succAbove j)), ∑ k, t1 (fun ω G => E ω G * Ho (fun j => o (i.succAbove j)) y θ ω G) (unM (fun j => o (i.succAbove j)) θ) (D1 k) y =
      ∑ k, t1 (fun ω G => E ω G * Ho (fun j => o (i.succAbove j)) y θ ω G) (unM (fun j => o (i.succAbove j)) θ) (D2 k) y) :
    ∑ k, Te (Function.update o i (D1 k)) E y = ∑ k, Te (Function.update o i (D2 k)) E y := by
  have key : ∀ D : Label M g, LO mG agree y D → Rint E D (fun j => o (i.succAbove j)) y ∧
      Te (Function.update o i D) E y = Rm E D (fun j => o (i.succAbove j)) y := fun D hD => by
    have hu : ∀ l, LO mG agree y (Function.update o i D l) := fun l => by
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hD
      · rw [Function.update_of_ne hl]; exact hL l
    have e2 : (fun j => Function.update o i D (i.succAbove j)) = fun j => o (i.succAbove j) := funext fun j => Function.update_of_ne (Fin.succAbove_ne i j) _ _
    have := Te_ins ev hE (Function.update o i D) hu i
    rw [Function.update_self, e2] at this
    exact this
  rw [Finset.sum_congr rfl fun k _ => (key (D1 k) (h1 k)).2, Finset.sum_congr rfl fun k _ => (key (D2 k) (h2 k)).2]
  unfold Rm
  rw [← integral_finset_sum _ fun k _ => (key (D1 k) (h1 k)).1, ← integral_finset_sum _ fun k _ => (key (D2 k) (h2 k)).1]
  exact integral_congr_ae h
/-- the factor of the others, almost everywhere: bounded, measurable, reads its supports, marks in its supports -/
theorem Ho_ae (ev : Ev M mG g) (hE : EO mG g E K) (o : Fin n → Label M g) (hL : ∀ i, LO mG agree y (o i)) (am : ∀ X X' ω ω', X ⊆ X' → agree X' ω ω' → agree X ω ω') (B : Finset M.Cell) (hB : ∀ j, Disjoint (o j).S B) :
    ∀ᵐ θ ∂piM o, (∃ K' : ℝ≥0, EO mG g (fun ω G => E ω G * Ho o y θ ω G) K') ∧ (∀ z ∈ unM o θ, M.mcell z ∉ B) ∧ ∀ p q : M.Hist × ML M, Same M agree (Finset.univ \ B) p q → Ho o y θ p.1 p.2 = Ho o y θ q.1 q.2 := by
  filter_upwards [hh_ae hL] with θ h
  refine ⟨⟨K * ∏ j, ⟨(o j).A, (hL j).A0⟩, EO.mul ev hE ?_ fun ω G => ?_⟩, fun z hz hB' => ?_, fun p q hs => ?_⟩
  · have e : (fun p : M.Hist × ML M => Ho o y θ p.1 p.2) = fun p => ∏ j, hh hL j ((p.1, p.2), θ j) := funext fun p => Finset.prod_congr rfl fun j _ => (h j).1 _ _
    rw [e]
    exact Finset.measurable_prod _ fun j _ => (hh_m hL j).comp ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)
  · unfold Ho; rw [norm_prod]; push_cast
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (h j).2.1 ω G
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hz
    exact Finset.disjoint_left.1 (hB j) ((hL j).inside _ z hj) hB'
  · refine Finset.prod_congr rfl fun j _ => (h j).2.2 p q ⟨am _ _ _ _ (fun z hz => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 (hB j) hz⟩) hs.1, ?_⟩
    have := congrArg (fun F : Finset M.Mk => F.filter fun z => M.mcell z ∈ (o j).S) hs.2
    simp only [Finset.filter_filter] at this
    have e : ∀ G : ML M, (G.filter fun z => M.mcell z ∈ Finset.univ \ B ∧ M.mcell z ∈ (o j).S) = G.filter fun z => M.mcell z ∈ (o j).S := fun G =>
      Finset.filter_congr fun z _ => ⟨fun h => h.2, fun h' => ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 (hB j) h'⟩, h'⟩⟩
    rwa [e, e] at this
end FH.PF
#print axioms FH.PF.rep1
#print axioms FH.PF.Ho_ae
