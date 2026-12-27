/-
FH.HY_Sim: **"The potentials do not change"** (proof of Theorem H.14, second paragraph): two families that differ only in the coefficients of labels with `m_A ≥ N` have, at every stage `k` with `2W_{k-1} ≤ N`, the same potentials (up to the names of the terms),
and the families of the stage differ again only in coefficients of labels with `m_A ≥ N` (`sim_stage`). No axioms, no `sorry`.
-/
import FH.C_Stmt
import FH.PB_Cls
open MeasureTheory
set_option linter.all false
noncomputable section
namespace FH.HY
open FH.C FH.PB Classical
variable {M : PM} {g : ℝ}
/-- the label with another coefficient -/
def setL (L : Label M g) (φ : M.Hist → ML M → L.Θ₀ → (∀ i, Tr M (M.nT g (L.r i))) → Fld → ℂ) : Label M g :=
  { S := L.S, m := L.m, Θ₀ := L.Θ₀, π₀ := L.π₀, marks := L.marks, nF := L.nF, x := L.x, r := L.r, f := φ, A := L.A }
lemma setL_f (L : Label M g) : setL L L.f = L := rfl
/-- same label up to the coefficient, and the same coefficient if `m < N` -/
def LS1 (N : ℕ) (L L' : Label M g) : Prop := ∃ φ, L' = setL L φ ∧ (L.m < N → φ = L.f)
lemma LS1.rfl' {N : ℕ} {L : Label M g} : LS1 N L L := ⟨L.f, rfl, fun _ => rfl⟩
lemma LS1.m {N : ℕ} {L L' : Label M g} (h : LS1 N L L') : L'.m = L.m := by obtain ⟨φ, rfl, -⟩ := h; rfl
lemma LS1.S {N : ℕ} {L L' : Label M g} (h : LS1 N L L') : L'.S = L.S := by obtain ⟨φ, rfl, -⟩ := h; rfl
lemma LS1.eq {N : ℕ} {L L' : Label M g} (h : LS1 N L L') (hm : L.m < N) : L' = L := by obtain ⟨φ, rfl, h⟩ := h; rw [h hm]; rfl
lemma LS1.tS {N : ℕ} {L L' : Label M g} (h : LS1 N L L') (R : ℝ) (W : ℕ) : tS R W L' = tS R W L := by obtain ⟨φ, rfl, -⟩ := h; rfl
def FSim (N : ℕ) (F F' : Fam M g) : Prop := ∃ e : F.ι ≃ F'.ι, ∀ a, LS1 N (F.lab a) (F'.lab (e a))
def PSim (U U' : Pot M) : Prop := ∃ e : U.ι ≃ U'.ι, ∀ a, U'.sup (e a) = U.sup a ∧ U'.val (e a) = U.val a
lemma PSim.tot {U U' : Pot M} (h : PSim U U') : U'.tot = U.tot := by
  obtain ⟨e, h⟩ := h
  funext y ω G; unfold Pot.tot; rw [← e.tsum_eq]; exact tsum_congr fun a => by rw [(h a).2]
lemma PSim.on {U U' : Pot M} (h : PSim U U') : U'.on = U.on := by
  classical
  obtain ⟨e, h⟩ := h
  funext X y ω G; unfold Pot.on; rw [← e.tsum_eq]; exact tsum_congr fun a => by rw [(h a).2, (h a).1]
lemma PSim.add {U U' V V' : Pot M} (h : PSim U U') (k : PSim V V') : PSim (U.add V) (U'.add V') := by
  obtain ⟨e, h⟩ := h; obtain ⟨e', k⟩ := k
  exact ⟨Equiv.sumCongr e e', fun a => by cases a with
    | inl a => exact h a
    | inr a => exact k a⟩
lemma GAi_on {U U' : Pot M} (h : U'.on = U.on) (L : Label M g) : (@GAi M g U' L) = @GAi M g U L := by
  funext y n q i ω G; unfold GAi Nint Dint; rw [h]
lemma GA_on {U U' : Pot M} (h : U'.on = U.on) (L : Label M g) : (@GA M g U' L) = @GA M g U L := by
  funext R y ω G; unfold GA; rw [GAi_on h]
section step
variable {N : ℕ} {U U' : Pot M} {F F' : Fam M g} (hU : PSim U U')
lemma elig_iff {W : ℕ} {L L' : Label M g} (h : LS1 N L L') : Elig W L ↔ Elig W L' := by unfold Elig; rw [h.m]
include hU in
theorem Vpot_sim (h : FSim N F F') (R : ℝ) {W : ℕ} (hW : 2 * W ≤ N) (j : ℕ) : PSim (Vpot U F R W j) (Vpot U' F' R W j) := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.subtypeEquiv fun a => elig_iff (h a), fun a => ?_⟩
  have q : F'.lab (e a.1) = F.lab a.1 := (h a.1).eq (lt_of_lt_of_le a.2 hW)
  constructor
  · show M.B (F'.lab (e a.1)).anchor (4 * R) = M.B (F.lab a.1).anchor (4 * R); rw [q]
  · show (fun ω G y => GA U' (F'.lab (e a.1)) R y ω G) = fun ω G y => GA U (F.lab a.1) R y ω G; rw [q, GA_on hU.on]
/-- the particles -/
def pE (e : F.ι ≃ F'.ι) (h : ∀ a, LS1 N (F.lab a) (F'.lab (e a))) (W : ℕ) : Particle F W ≃ Particle F' W := Equiv.sumCongr e (e.subtypeEquiv fun a => elig_iff (h a))
lemma pE_lab (e : F.ι ≃ F'.ι) (h : ∀ a, LS1 N (F.lab a) (F'.lab (e a))) (W : ℕ) (p : Particle F W) : LS1 N p.lab (pE e h W p).lab ∧ (pE e h W p).tru = p.tru := by
  cases p with
  | inl a => exact ⟨h a, rfl⟩
  | inr a => exact ⟨h a.1, rfl⟩
include hU in
lemma pE_as (e : F.ι ≃ F'.ι) (h : ∀ a, LS1 N (F.lab a) (F'.lab (e a))) {W : ℕ} (hW : 2 * W ≤ N) (R c₀ : ℝ) (p : Particle F W) : LS1 N (p.asLabel U F R W c₀) ((pE e h W p).asLabel U' F' R W c₀) := by
  cases p with
  | inl a => exact h a
  | inr a =>
    have q : F'.lab (e a.1) = F.lab a.1 := (h a.1).eq (lt_of_lt_of_le a.2 hW)
    have : Particle.asLabel U' F' R W c₀ (pE e h W (Sum.inr a)) = Particle.asLabel U F R W c₀ (Sum.inr a) := by
      show Particle.asLabel U' F' R W c₀ (Sum.inr ⟨e a.1, _⟩) = _
      unfold Particle.asLabel; dsimp only
      rw [q, GA_on hU.on]
    rw [this]; exact LS1.rfl'
/-- a cluster as a function of its members -/
def gcl (n : ℕ) (S : Finset M.Cell) (P : Fin n → Label M g) : Label M g :=
  { S := S
    m := ∑ i, (P i).m
    Θ₀ := ∀ i, (P i).Θ₀
    π₀ := Measure.pi fun i => (P i).π₀
    marks := fun θ => Finset.univ.biUnion fun i => (P i).marks (θ i)
    nF := Σ i, (P i).nF
    x := fun a => (P a.1).x a.2
    r := fun a => (P a.1).r a.2
    f := fun ω G θ s y => ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y
    A := ((n.factorial : ℝ)⁻¹) * ∏ i, (P i).A }
lemma gcl_sim {n : ℕ} {S : Finset M.Cell} {P P' : Fin n → Label M g} (h : ∀ i, LS1 N (P i) (P' i)) : LS1 N (gcl n S P) (gcl n S P') := by
  choose φ e l using h
  obtain rfl : P' = fun i => setL (P i) (φ i) := funext e
  refine ⟨fun ω G θ s y => ((n.factorial : ℂ)⁻¹) * ∏ i, φ i ω G (θ i) (fun k => s ⟨i, k⟩) y, rfl, fun hm => ?_⟩
  have : ∀ i, φ i = (P i).f := fun i => l i (lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (P i).m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hm)
  funext ω G θ s y
  show _ = ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y
  simp only [this]
/-- the clusters -/
def cE (e : F.ι ≃ F'.ι) (h : ∀ a, LS1 N (F.lab a) (F'.lab (e a))) (R : ℝ) (W : ℕ) : CIx F R W ≃ CIx F' R W :=
  Equiv.subtypeEquiv (Equiv.sigmaCongrRight fun n => Equiv.arrowCongr (Equiv.refl (Fin n)) (pE e h W)) fun c => by
    have a : ∀ i, tS R W (((Equiv.sigmaCongrRight fun n => Equiv.arrowCongr (Equiv.refl (Fin n)) (pE e h W)) c).2 i).lab = tS R W (c.2 i).lab := fun i => (pE_lab e h W (c.2 i)).1.tS R W
    have b : ∀ i, (((Equiv.sigmaCongrRight fun n => Equiv.arrowCongr (Equiv.refl (Fin n)) (pE e h W)) c).2 i).tru = (c.2 i).tru := fun i => (pE_lab e h W (c.2 i)).2
    have d : ∀ i, (((Equiv.sigmaCongrRight fun n => Equiv.arrowCongr (Equiv.refl (Fin n)) (pE e h W)) c).2 i).lab.S = (c.2 i).lab.S := fun i => (pE_lab e h W (c.2 i)).1.S
    simp only [a, b, d]; exact Iff.rfl
include hU in
theorem newFam_sim (h : FSim N F F') (R : ℝ) {W : ℕ} (hW : 2 * W ≤ N) (j : ℕ) (c₀ ε' : ℝ) : FSim N (newFam U F R W j c₀ ε') (newFam U' F' R W j c₀ ε') := by
  have V := (Vpot_sim hU h R hW j).on
  obtain ⟨e, h⟩ := h
  refine ⟨Equiv.sumCongr (cE e h R W) (Equiv.sumCongr (e.subtypeEquiv fun a => not_congr (elig_iff (h a))) (Equiv.prodCongr (Equiv.refl _) (e.subtypeEquiv fun a => elig_iff (h a)))), fun a => ?_⟩
  rcases a with c | a | ⟨k, a⟩
  · have s := gcl_sim (S := Finset.univ.biUnion fun i => tS R W (c.1.2 i).lab) (fun i => pE_as hU e h hW R c₀ (c.1.2 i))
    have t : (Finset.univ.biUnion fun i => tS R W (pE e h W (c.1.2 i)).lab) = Finset.univ.biUnion fun i => tS R W (c.1.2 i).lab := by
      congr 1; funext i; exact (pE_lab e h W (c.1.2 i)).1.tS R W
    have t' : cluster U' F' R W c₀ (cE e h R W c) = gcl c.1.1 (Finset.univ.biUnion fun i => tS R W (c.1.2 i).lab) (fun i => (pE e h W (c.1.2 i)).asLabel U' F' R W c₀) := by
      rw [← t]; rfl
    show LS1 N (cluster U F R W c₀ c) (cluster U' F' R W c₀ (cE e h R W c))
    rw [t']; exact s
  · exact h a.1
  · have q : F'.lab (e a.1) = F.lab a.1 := (h a.1).eq (lt_of_lt_of_le a.2 hW)
    have r : (resF U' F' R W j) = resF U F R W j := by funext Q y ω G; unfold resF; rw [V]
    have : (newFam U' F' R W j c₀ ε').lab (.inr (.inr (k, ⟨e a.1, (elig_iff (h a.1)).1 a.2⟩))) = (newFam U F R W j c₀ ε').lab (.inr (.inr (k, a))) := by
      show (if k = 0 then failed R W (F'.lab (e a.1)) else if k = 1 then trueRes U' F' R W j ε' (F'.lab (e a.1)) else dumRes U' F' R W j c₀ ε' (F'.lab (e a.1))) =
        if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c₀ ε' (F.lab a.1)
      rw [q]
      have t1 : trueRes U' F' R W j ε' (F.lab a.1) = trueRes U F R W j ε' (F.lab a.1) := by unfold trueRes; rw [r]
      have t2 : dumRes U' F' R W j c₀ ε' (F.lab a.1) = dumRes U F R W j c₀ ε' (F.lab a.1) := by unfold dumRes; rw [r, GAi_on hU.on]
      rw [t1, t2]
    show LS1 N _ ((newFam U' F' R W j c₀ ε').lab (.inr (.inr (k, ⟨e a.1, _⟩))))
    rw [this]; exact LS1.rfl'
end step
/-- **all stages** -/
theorem sim_stage {N : ℕ} {F F' : Fam M g} (h : FSim N F F') (c : Cst) (R₀ : ℝ) : ∀ k, 2 ^ k ≤ N → PSim (stage c R₀ F k).1 (stage c R₀ F' k).1 ∧ FSim N (stage c R₀ F k).2 (stage c R₀ F' k).2
  | 0, _ => ⟨⟨Equiv.refl _, fun a => a.elim⟩, h⟩
  | k + 1, hk => by
    have hk' : 2 * 2 ^ k ≤ N := by rw [pow_succ] at hk; omega
    obtain ⟨a, b⟩ := sim_stage h c R₀ k (by have := Nat.pos_of_ne_zero (pow_ne_zero k (two_ne_zero (α := ℕ))); omega)
    exact ⟨a.add (Vpot_sim a b _ hk' k), newFam_sim a b _ hk' k _ _⟩
/-- (LC) and (C25) see the potential only through its values -/
theorem lcr_sim {ok : Finset M.Cell → ML M → Prop} {R r₀ K Ccl ccl Clow : ℝ} {U U' : Pot M} (h : PSim U U') (l : LCr M ok g R U r₀ K Ccl ccl Clow) : LCr M ok g R U' r₀ K Ccl ccl Clow := by
  refine ⟨?_, ?_⟩
  · rw [h.on]; exact l.C12
  · rw [h.on]; exact l.C13
end FH.HY
#print axioms FH.HY.sim_stage
#print axioms FH.HY.lcr_sim
