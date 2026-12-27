/-
W17_ZOp. The z operator of the text (H.4): every nonzero entry of the generator at a = 0 is
multiplied by i j, j the selected edge flow of the change of the doubled charge. `zOp` is
`W14.Chan.opOf` for the z slopes. Here: its entries on the actual letters, and it is Hermitian.
-/
import FH.W17_LTie
import FH.C86F_Hermitian
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W17
open Classical FH.PC FH.PD FH.C86Q FH.W14 FH.W14.Chan FH.C86F

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d]

/-- **the z operator of the bond i** -/
def zOp (h₂ : 2 ≤ d) (i : Link d) : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ :=
  opOf b ε P hor d (fun a => zro a i) fun v => zve h₂ v i

/-- `Tied` of the z channel (W14_Chan) -/
theorem tied_z (hD : D.Good) (h₂ : 2 ≤ d) : Tied b ε P hor d (fun _ i => zOp b ε P hor d h₂ i) (fun _ => zro) (fun _ => zve h₂) :=
  tied_of hD (fun _ => zro) fun _ => zve h₂

/-- reading the current through the vertex changes nothing at a nonzero entry -/
theorem current_on (l : Lt (FHG.tor d)) {β α : Sl d → b.Λ} (h : ∀ x, x ∉ l.X D → β x = α x) :
    C86F.current b l (FH.PB.onX b d (l.X D) β) (FH.PB.onX b d (l.X D) α) = C86F.current b l β α := by
  have e : C86F.delta (s := FHG.tor d) b (FH.PB.onX b d (l.X D) β) (FH.PB.onX b d (l.X D) α) = C86F.delta (s := FHG.tor d) b β α := by
    funext x
    unfold C86F.delta FH.PB.onX
    by_cases hx : x ∈ l.X D
    · simp only [if_pos hx]
    · simp only [if_neg hx]; rw [h x hx]; ring
  unfold C86F.current; rw [e]

/-- **the z entry of a letter** -/
theorem z_letter (hD : D.Good) (h₂ : 2 ≤ d) (i : Link d) (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ) :
    (D.τ : ℂ) * sit b (FHG.tor d) (l.mat D ε hor) β α * zve h₂ (vtx b ε hor d l β α) i =
      weight₀ b ε hor l β α * (Complex.I * (C86F.current b l β α (lkB d h₂ i) : ℂ)) := by
  have w : weight₀ b ε hor l β α = (if l.src = 0 ∧ l.skew = false then (D.τ : ℂ) else 0) * sit b (FHG.tor d) (l.mat D ε hor) β α := rfl
  rw [w]
  by_cases s0 : sit b (FHG.tor d) (l.mat D ε hor) β α = 0
  · rw [s0]; simp
  have A := A6S_of hD b ε hor d l β α
  have off : ∀ x, x ∉ l.X D → β x = α x := by
    by_contra n; rw [if_neg n] at A; exact s0 A
  have on : sit b (FHG.tor d) (l.mat D ε hor) (FH.PB.onX b d (l.X D) β) (FH.PB.onX b d (l.X D) α) ≠ 0 := fun h => by
    rw [if_pos off, h, mul_zero] at A; exact s0 A
  have fl : FH.C86F.Physical.flowJ b ε hor h₂ (vtx b ε hor d l β α) i = C86F.current b l β α (lkB d h₂ i) := by
    rw [← current_on b d l off]
    exact if_neg on
  have z : zve h₂ (vtx b ε hor d l β α) i = (if l.skew then (0:ℂ) else 1) * (Complex.I * (C86F.current b l β α (lkB d h₂ i) : ℂ)) := by
    unfold zve; rw [fl]; rfl
  rw [z]
  cases k : l.skew
  · by_cases s : l.src = 0
    · simp [s]
    · rw [current_source hD s s0]; simp
  · simp

/-- ordinary part of an entry of the z operator -/
def zOrd (i : Link d) (β α : Sl d → b.Λ) : ℂ :=
  ∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then (rt P 0 FHG.Fld.zero a.1 : ℂ) * zro (.inl a) i else 0

/-- **entries of the z operator** -/
theorem z_entry (hD : D.Good) (h₂ : 2 ≤ d) (i : Link d) (β α : Sl d → b.Λ) :
    (D.τ : ℂ) * sit b (FHG.tor d) (opS d (zOp b ε P hor d h₂ i)) β α =
      zOrd b P d i β α + ∑' l : Lt (FHG.tor d), weight₀ b ε hor l β α * (Complex.I * (C86F.current b l β α (lkB d h₂ i) : ℂ)) := by
  rw [tied_z b ε P hor d hD h₂ 0 i β α]
  unfold genW
  exact congrArg₂ (· + ·) rfl (tsum_congr fun l => z_letter b ε hor d hD h₂ i l β α)

theorem ord_symm (p q p' q' : Letter) : ordMove p' q' p q = ordMove p q p' q' := by
  cases p <;> cases q <;> cases p' <;> cases q' <;> rfl

theorem zOrd_eq (h₂ : 2 ≤ d) (i : Link d) (β α : Sl d → b.Λ) : zOrd b P d i β α = Complex.I *
    ((if (∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x then
        (if ordMove (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd))) = true then
          P.τ/2 * (((b.prox (α (vP d i.fst))).n - (b.prox (β (vP d i.fst))).n : ℤ) : ℝ) else 0) else 0 : ℝ) : ℂ) := by
  rw [← ev_link b d h₂ i (fun p _ p' _ => P.τ/2 * ((p.n - p'.n : ℤ) : ℝ)) β α, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rt_zero]
  obtain ⟨e, he⟩ := a
  cases e with
  | move x h p q p' q' =>
    change (if _ then ((P.τ / 2 : ℝ) : ℂ) * (Complex.I * ((if i = ((vP d).symm (tp d x), !h) then ((p.n - p'.n : ℤ) : ℝ) else 0 : ℝ) : ℂ)) else 0) =
      Complex.I * ((if _ then (if i = ((vP d).symm (tp d x), !h) then P.τ / 2 * ((p.n - p'.n : ℤ) : ℝ) else 0) else 0 : ℝ) : ℂ)
    split_ifs <;> push_cast <;> ring
  | pin x a a' =>
    change (if _ then _ * (Complex.I * ((0:ℝ) : ℂ)) else 0) = Complex.I * ((if _ then (0:ℝ) else 0 : ℝ) : ℂ)
    split_ifs <;> simp

theorem zOrd_herm (h₂ : 2 ≤ d) (i : Link d) (β α : Sl d → b.Λ) : star (zOrd b P d i α β) = zOrd b P d i β α := by
  rw [zOrd_eq b P d h₂, zOrd_eq b P d h₂, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← mul_neg, ← Complex.ofReal_neg]
  congr 2
  have c : ((∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (β x) = true ∧ b.succ (α x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → α x = β x) ↔
      ((∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x) :=
    ⟨fun h => ⟨fun x hx => (h.1 x hx).symm, fun x hx => (h.2 x hx).symm⟩, fun h => ⟨fun x hx => (h.1 x hx).symm, fun x hx => (h.2 x hx).symm⟩⟩
  rw [if_congr c rfl rfl, ord_symm]
  split_ifs
  · push_cast; ring
  · simp
  · simp

theorem z_letter_herm (h₂ : 2 ≤ d) (i : Link d) (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ) :
    star (weight₀ b ε hor l α β * (Complex.I * (C86F.current b l α β (lkB d h₂ i) : ℂ))) =
      weight₀ b ε hor (mirror l) β α * (Complex.I * (C86F.current b (mirror l) β α (lkB d h₂ i) : ℂ)) := by
  rw [mirror_weight, conjTranspose_apply, mirror_current]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply]
  push_cast; ring

/-- the entries of the z operator are Hermitian -/
theorem z_entry_herm (hD : D.Good) (h₂ : 2 ≤ d) (i : Link d) : Herm (sit b (FHG.tor d) (opS d (zOp b ε P hor d h₂ i))) := by
  have t0 : (D.τ : ℂ) ≠ 0 := by exact_mod_cast hD.τpos.ne'
  unfold Herm
  ext β α
  rw [conjTranspose_apply]
  refine mul_left_cancel₀ t0 ?_
  rw [z_entry b ε P hor d hD h₂ i β α, ← zOrd_herm b P d h₂ i β α]
  have h := congrArg star (z_entry b ε P hor d hD h₂ i α β)
  rw [star_mul', star_add, Complex.star_def, Complex.conj_ofReal] at h
  refine h.trans (congrArg₂ (· + ·) rfl ?_)
  refine Eq.trans ?_ ((mirrorEquiv (FHG.tor d)).tsum_eq fun l => weight₀ b ε hor l β α * (Complex.I * (C86F.current b l β α (lkB d h₂ i) : ℂ)))
  rw [Complex.conj_tsum]
  exact tsum_congr fun l => z_letter_herm b ε hor d h₂ i l β α

/-- **the z operator is Hermitian** -/
theorem z_herm (hD : D.Good) (h₂ : 2 ≤ d) (i : Link d) : Herm (zOp b ε P hor d h₂ i) := by
  have h := z_entry_herm b ε P hor d hD h₂ i
  have k : (opS d (zOp b ε P hor d h₂ i))ᴴ = opS d (zOp b ε P hor d h₂ i) := by
    have e : ∀ M : M2 (FHG.tor d), (Um b (FHG.tor d))ᴴ * sit b (FHG.tor d) M * Um b (FHG.tor d) = M := fun M => by
      have u := Um2 b (FHG.tor d)
      unfold sit
      calc _ = ((Um b (FHG.tor d))ᴴ * Um b (FHG.tor d)) * M * ((Um b (FHG.tor d))ᴴ * Um b (FHG.tor d)) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [u]; exact (Matrix.mul_one _).trans (Matrix.one_mul _)
    unfold Herm at h
    rw [← FH.PC.sit_star] at h
    rw [← e (opS d (zOp b ε P hor d h₂ i))ᴴ, h, e]
  unfold Herm
  ext p q
  have r := congrFun (congrFun k (occ d p)) (occ d q)
  rw [show opS d (zOp b ε P hor d h₂ i) = _ from opS_occ d _] at r
  exact r

#print axioms z_letter
#print axioms z_entry
#print axioms z_herm
end FH.W17
