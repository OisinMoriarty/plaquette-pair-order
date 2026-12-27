/-
W17_LTie. The l channel: the slopes `onLink` (0 at every vertex) are tied to the ordinary rate
of the bond between successful sites, `HR.D84G.rate` (norm at most 2 in every volume).
-/
import FH.W14_Chan
import FH.D84G_Rate
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W17
open Classical FH.PC FH.PD FH.C86Q FH.W14 FH.W14.Chan

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d]

/-- the zero field -/
def fz (h : Bool) : FHG.Fld := { b1 := 0, b2 := 0, v := 0, s := 0, hor := h }

theorem opS_rate (h₂ : 2 ≤ d) (i : Link d) : opS d (D84G.rate D i) =
    PP D (FHG.tor d) (PA.Xe _ (lkB d h₂ i)) * Bnd (FHG.tor d) D (fz true) (lkB d h₂ i) * PP D (FHG.tor d) (PA.Xe _ (lkB d h₂ i)) := by
  have t : tiltB (FHG.tor d) (fz true) (lkB d h₂ i) = 0 := by unfold tiltB; split_ifs <;> rfl
  have B : Bnd (FHG.tor d) D (fz true) (lkB d h₂ i) = (1/2:ℂ) • two ((D.bF (bsn (lkB d h₂ i)))ᴴ * D.bF (bfs (lkB d h₂ i)) +
      ((D.bF (bsn (lkB d h₂ i)))ᴴ * D.bF (bfs (lkB d h₂ i)))ᴴ) := by
    unfold Bnd
    rw [t, show (fz true).s = 0 from rfl]
    simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, ite_self, add_zero]
  rw [B]
  cases d with
  | zero => omega
  | succ n =>
    unfold PA.Xe
    rw [lkB_sn, lkB_fs]
    rfl

/-- the free events with a weight g on the bond i -/
theorem ev_link (h₂ : 2 ≤ d) (i : Link d) (g : Letter → Letter → Letter → Letter → ℝ) (β α : Sl d → b.Λ) :
    (∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then
      (match a.1 with
        | .move x h p q p' q' => if i = ((vP d).symm (tp d x), !h) then g p q p' q' else 0
        | .pin .. => (0:ℝ)) else 0) =
      if (∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x then
        (if ordMove (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd))) = true then
          g (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd))) else 0) else 0 := by
  let F : FreeEvent → ℝ := fun e => match e with
    | .move x h p q p' q' => if i = ((vP d).symm (tp d x), !h) then g p q p' q' else 0
    | .pin .. => 0
  have at' : ∀ (e : Link d) q, F (ie (.inl (e,q) : PA.Ix d)) = if i = e then g q.1 q.2.1 q.2.2.1 q.2.2.2 else 0 := fun e q => by
    obtain ⟨a, c, a', c'⟩ := q
    change (if i = ((vP d).symm (PA.tp d (PA.pt (vP d e.fst))), !!e.2) then _ else 0) = _
    rw [tp_pt, Equiv.symm_apply_apply, Bool.not_not]; rfl
  have h := ev_bond b d h₂ i F (fun e q he => by rw [at', if_neg fun k => he k.symm]) (fun _ _ => rfl) β α
  rw [at', if_pos rfl] at h
  exact h

theorem rt_zero (P : Params) (e : FreeEvent) : rt P 0 FHG.Fld.zero e = amplitude P 0 e := by
  have : dsp FHG.Fld.zero e = 0 := by cases e <;> simp [dsp, FHG.Fld.zero]
  unfold rt; rw [this, Real.exp_zero, show FHG.Fld.zero.s = 0 from rfl]; ring

/-- **the l-probe is tied to the ordinary rate** -/
theorem tied_l (hD : D.Good) (hτ : P.τ = D.τ) (h₂ : 2 ≤ d) :
    Tied b ε P hor d (fun _ (i : Link d) => D84G.rate D i) (fun _ => lro) (fun _ _ _ => 0) := by
  intro _ i β α
  dsimp only
  have ne : bfs (lkB d h₂ i) ≠ bsn (lkB d h₂ i) := by
    rw [lkB_fs, lkB_sn]; exact fun h => fs_ne2 h₂ i ((vP d).injective h)
  have m : ∀ x : (FHG.tor d).V, x ∈ PA.Xe (FHG.tor d) (lkB d h₂ i) ↔ x = vP d i.fst ∨ x = vP d i.snd := fun x => by
    unfold PA.Xe; rw [Finset.mem_insert, Finset.mem_singleton, lkB_fs, lkB_sn]; exact Iff.rfl
  have t : tiltB (FHG.tor d) (fz true) (lkB d h₂ i) = 0 := by unfold tiltB; split_ifs <;> rfl
  have k : skB (FHG.tor d) (fz true) (lkB d h₂ i) = 0 := by unfold skB; split_ifs <;> rfl
  rw [opS_rate d h₂ i, bond_entry b _ hD _ _ ne, t, k, lkB_fs, lkB_sn]
  unfold genW
  simp only [mul_zero, tsum_zero, add_zero]
  have e1 : (∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then (rt P 0 FHG.Fld.zero a.1 : ℂ) * lro (.inl a) i else 0) =
      ((∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then
        (match a.1 with
          | .move x h p q p' q' => if i = ((vP d).symm (tp d x), !h) then (fun _ _ _ _ => P.τ/2) p q p' q' else 0
          | .pin .. => (0:ℝ)) else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rt_zero]
    obtain ⟨e, he⟩ := a
    cases e with
    | move x h a c a' c' =>
      change (if _ then ((P.τ / 2 : ℝ) : ℂ) * ((if i = ((vP d).symm (tp d x), !h) then (1:ℝ) else 0 : ℝ) : ℂ) else 0) =
        ((if _ then (if i = ((vP d).symm (tp d x), !h) then P.τ / 2 else 0) else 0 : ℝ) : ℂ)
      split_ifs <;> simp
    | pin x a a' =>
      change (if _ then _ * ((0:ℝ) : ℂ) else 0) = _
      split_ifs <;> simp
  rw [e1, ev_link b d h₂ i]
  have c : (((∀ x ∈ PA.Xe (FHG.tor d) (lkB d h₂ i), b.succ (β x) = true) ∧ ∀ x ∈ PA.Xe (FHG.tor d) (lkB d h₂ i), b.succ (α x) = true) ∧ ∀ z, z ∉ PA.Xe (FHG.tor d) (lkB d h₂ i) → β z = α z) ↔
      ((∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x) :=
    ⟨fun h => ⟨fun x hx => ⟨h.1.2 x ((m x).2 hx), h.1.1 x ((m x).2 hx)⟩, fun x hx => h.2 x fun k => hx ((m x).1 k)⟩,
      fun h => ⟨⟨fun x hx => (h.1 x ((m x).1 hx)).2, fun x hx => (h.1 x ((m x).1 hx)).1⟩, fun x hx => h.2 x fun k => hx ((m x).2 k)⟩⟩
  rw [if_congr c rfl rfl]
  unfold mvW
  by_cases W : (∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x
  · rw [if_pos W, if_pos W]
    by_cases o : ordMove (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd))) = true
    · have o1 : ordMove (b.prox (α (vE d i.fst))) (b.prox (α (vE d i.snd))) (b.prox (β (vE d i.fst))) (b.prox (β (vE d i.snd))) = true := o
      rw [if_pos o, if_pos o1, hτ]
      simp only [zero_mul, Real.exp_zero, mul_one, add_zero]
      push_cast; ring
    · have o1 : ¬ ordMove (b.prox (α (vE d i.fst))) (b.prox (α (vE d i.snd))) (b.prox (β (vE d i.fst))) (b.prox (β (vE d i.snd))) = true := o
      rw [if_neg o, if_neg o1]; simp
  · rw [if_neg W, if_neg W]; simp

#print axioms opS_rate
#print axioms tied_l
end FH.W17
