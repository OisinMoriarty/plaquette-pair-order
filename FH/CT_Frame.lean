import FH.CT_Alg
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

/-- A bijection between two spatial windows, represented by total maps. -/
structure Frame (S T : Type) where
  X : Finset S
  Y : Finset T
  u : S → T
  v : T → S
  forth : ∀ x ∈ X, u x ∈ Y
  back : ∀ y ∈ Y, v y ∈ X
  vu : ∀ x ∈ X, v (u x) = x
  uv : ∀ y ∈ Y, u (v y) = y

namespace Frame
variable (a : Frame S T)
def rev : Frame T S := ⟨a.Y,a.X,a.v,a.u,a.back,a.forth,a.uv,a.vu⟩
@[simp] theorem rev_rev : a.rev.rev = a := rfl
theorem inj : Set.InjOn a.u a.X :=
  fun x hx y hy h => (a.vu x hx).symm.trans ((congrArg a.v h).trans (a.vu y hy))
theorem img : a.X.image a.u = a.Y := by
  ext y
  exact ⟨fun h => by obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 h; exact a.forth x hx,
    fun h => Finset.mem_image.2 ⟨a.v y,a.back y h,a.uv y h⟩⟩
theorem prod {R : Type} [CommMonoid R] (f : T → R) :
    (∏ y ∈ a.Y, f y) = ∏ x ∈ a.X, f (a.u x) :=
  (congrArg (fun L : Finset T => ∏ y ∈ L, f y) a.img.symm).trans (Finset.prod_image a.inj)
theorem sum {R : Type} [AddCommMonoid R] (f : T → R) :
    (∑ y ∈ a.Y, f y) = ∑ x ∈ a.X, f (a.u x) :=
  (congrArg (fun L : Finset T => ∑ y ∈ L, f y) a.img.symm).trans (Finset.sum_image a.inj)
def Ordered (o : S → ℕ) (o' : T → ℕ) : Prop :=
  ∀ x ∈ a.X, ∀ y ∈ a.X, o x < o y ↔ o' (a.u x) < o' (a.u y)
theorem Ordered.rev {a : Frame S T} {o : S → ℕ} {o' : T → ℕ}
    (h : a.Ordered o o') : a.rev.Ordered o' o := by
  intro x hx y hy
  simpa only [a.uv x hx, a.uv y hy] using (h _ (a.back x hx) _ (a.back y hy)).symm

/-- Rank-one vacuum at all unmatched sites, identity on the matched sites. -/
def vac (D : Local) (X : Finset S) (s : S → Loc) : ℂ := ∏ x ∈ Xᶜ, (D.v2 (s x) : ℂ)
def chk (s : S → Loc) (t : T → Loc) : Prop := ∀ x ∈ a.X, s x = t (a.u x)
open Classical in
def R (D : Local) : Matrix (S → Loc) (T → Loc) ℂ := fun s t =>
  if a.chk s t then vac D a.X s * vac D a.Y t else 0

lemma chk_flip (s : S → Loc) (t : T → Loc) : a.rev.chk t s ↔ a.chk s t := by
  constructor
  · intro h x hx
    simpa only [rev,a.vu x hx] using (h (a.u x) (a.forth x hx)).symm
  · intro h y hy
    simpa only [rev,a.uv y hy] using (h (a.v y) (a.back y hy)).symm

lemma flip (D : Local) : (a.R D)ᴴ = a.rev.R D := by
  ext t s
  rw [conjTranspose_apply]
  unfold R
  rw [chk_flip]
  split_ifs <;> simp [vac,rev,mul_comm]
end Frame

#print axioms Frame.flip
end FH.CT
