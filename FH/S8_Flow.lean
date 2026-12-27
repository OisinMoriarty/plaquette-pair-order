/-
FH.S8_Flow. Restriction of prescribed actions to a layer.
Net parity is additive across the seam.
-/
import FH.S8_Rows
noncomputable section
namespace FH.S8
open FH FH.HX.Cu FH.QG
open Classical
variable {ι : Type} {Q D U : Box} {B : ι → Box}
    {L : List Action} {u v w : Word} {P : Params} {s t : ℝ}

def clip (R : Box) (L : List Action) := L.filter fun a => inB R a

def slice (R : Box) (L : List Action) (u v : Word) : Record := ⟨u,v,clip R L⟩

theorem clip_sub (R : Box) (L : List Action) : (clip R L).Sublist L := List.filter_sublist

@[simp] theorem mem_clip (R : Box) (L : List Action) (a : Action) :
    a ∈ clip R L ↔ a ∈ L ∧ inB R a := by simp [clip]

theorem live_clip (R : Box) (L : List Action) (u v : Word) : Live R (slice R L u v) :=
  fun a ha => ((mem_clip R L a).mp ha).2

def Clean (Q : Box) (t : ℝ) (L : List Action) :=
  ∀ a ∈ L, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ≠ t

theorem clean {lam : Record} (h : Live Q lam) (sub : lam.acts.Sublist L) (e : Safe P s L t) :
    Clean Q t lam.acts := by
  intro a ha
  obtain ⟨i,h1,h2⟩ := h _ ha
  refine ⟨i,h1,h2,?_⟩
  intro eq
  have x := e a (sub.subset ha)
  rw [eq,sub_self,abs_zero] at x
  exact not_le_of_gt (Real.exp_pos _) x

def charge (L : List Action) := (L.map fun a => a.u.dpar).sum

theorem charge_cons (Q : Box) (a : Action) (L : List Action) :
    charge (clip Q (a::L)) = (if inB Q a then a.u.dpar else 0) + charge (clip Q L) := by
  by_cases b : inB Q a <;> simp [charge,clip,b]

theorem Rows.rlow (h : Rows Q D B) (u v w : Word) (L : List Action) :
    rP (pair D B) Q ⟨u,v,L⟩ w [] none = slice D L u w := by
  simp [rP,recP,hv,pair,wl,wr,h.fromQ,slice,clip]

theorem Rows.rhigh (h : Rows Q D B) (u v w : Word) (L : List Action) (i : ι) :
    rP (pair D B) Q ⟨u,v,L⟩ w [] (some i) = slice (B i) L w v := by
  have ne : (B i).t0 ≠ Q.t0 := by rw [(h.high i).1];exact h.range.1.ne'
  simp [rP,recP,hv,pair,wl,wr,ne,slice,clip]

variable [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem separate (h : Two Finset.univ B Q t) (c : Clean Q t L) :
    ∑ i, charge (clip (B i) L) = charge L := by
  induction L with
  | nil => simp [clip,charge]
  | cons a L ih =>
    have d := c a List.mem_cons_self
    obtain ⟨i,_,x,y,z⟩ := h.D.cov a.u.x d.1 a.t d.2.1 d.2.2.1 d.2.2.2
    simp only [charge_cons,Finset.sum_add_distrib,ih (fun a ha => c a (List.mem_cons_of_mem _ ha))]
    rw [Finset.sum_eq_single i,if_pos (show inB (B i) a from ⟨x,y,z⟩)]
    · rfl
    · intro j hj ne
      exact if_neg (fun b => ne (h.D.dis _ hj _ (Finset.mem_univ _) _ _ b.1 b.2 x ⟨y,z⟩))
    · simp

theorem Rows.conserve (h : Rows Q D B) (c : Clean Q D.t1 L) (u v w : Word) :
    netParity Q ⟨u,v,L⟩ = netParity D (slice D L u w) +
      ∑ i, netParity (B i) (slice (B i) L w v) := by
  have t := separate h.two c
  rw [Fintype.sum_option] at t
  simp only [pair] at t
  change parity Q.sites v - parity Q.sites u - charge L = parity D.sites w - parity D.sites u -
    charge (clip D L) + ∑ i, (parity (B i).sites v - parity (B i).sites w - charge (clip (B i) L))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,h.sites.par,h.sites.par,h.low,← t]
  ring

#print axioms Rows.conserve
end FH.S8
