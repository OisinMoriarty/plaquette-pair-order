import FH.CT_Phase
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Frame

variable {s t : FHG.Shape} {a : Frame s.V t.V}
    {R : Matrix (s.V → Loc) (t.V → Loc) ℂ} {b : SBas D}
    {p : (s.V → Loc) × (s.V → Loc)} {q : (t.V → Loc) × (t.V → Loc)}
    {α β : s.V → b.Λ} {α' β' : t.V → b.Λ}

/-- Two configurations with the vacuum at all unpaired sites. -/
structure States (b : SBas D) (a : Frame S T) (l : S → b.Λ) (r : T → b.Λ) : Prop where
  on : ∀ x ∈ a.X, l x = r (a.u x)
  out : ∀ x ∉ a.X, l x = b.lab .e
  out' : ∀ y ∉ a.Y, r y = b.lab .e

theorem States.rev (h : States b a α α') : States b a.rev α' α :=
  ⟨fun y hy => by simpa only [Frame.rev, a.uv y hy] using
      (h.on _ (a.back _ hy)).symm, h.out',h.out⟩

def tau (b : SBas D) (a : Frame S T) (t : T → Loc) (t' : T → Loc)
    (x : S) (p : Loc × Loc) : ℂ :=
  if x ∈ a.X then if p = (t (a.u x),t' (a.u x)) then 1 else 0 else b.u (b.lab .e) p

lemma vacD (b : SBas D) (a : Frame S T) (r r' : S → Loc) (t t' : T → Loc) :
    (a.R D ⊗ₖ a.R D) (r,r') (t,t') =
    (∏ x, tau b a t t' x (r x,r' x)) * (vac D a.Y t * vac D a.Y t') := by
  rw [kronecker_apply, ← Finset.prod_mul_prod_compl a.X]
  have g : (∏ x ∈ a.Xᶜ, tau b a t t' x (r x,r' x)) =
      vac D a.X r * vac D a.X r' := by
    unfold vac
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx => by rw [tau,if_neg (Finset.mem_compl.1 hx),b.he]
  rw [g]
  by_cases h : a.chk r t ∧ a.chk r' t'
  · have e : (∏ x ∈ a.X, tau b a t t' x (r x,r' x)) = 1 :=
      Finset.prod_eq_one fun x hx => by rw [tau,if_pos hx,if_pos (Prod.ext (h.1 _ hx) (h.2 _ hx))]
    rw [R,R,if_pos h.1,if_pos h.2,e]
    ring
  · have n : ∃ x ∈ a.X, (r x,r' x) ≠ (t (a.u x),t' (a.u x)) := by
      by_contra! hh
      exact h ⟨fun x hx => congrArg Prod.fst (hh x hx),fun x hx => congrArg Prod.snd (hh x hx)⟩
    obtain ⟨x,hx,e⟩ := n
    rw [Finset.prod_eq_zero hx (by rw [tau,if_pos hx,if_neg e]),zero_mul,zero_mul]
    unfold R
    split_ifs <;> simp_all only [and_self,not_true_eq_false,zero_mul,mul_zero]
end Frame

#print axioms Frame.vacD
end FH.CT
