/-
Local consistency and identification of the prescribed units. No global legality assumption on the auxiliary history is needed.
-/
import FH.CY_Refill
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

variable {Ω Ω' : Pl d → ℝ → Prop} {A : Finset (MkB d J)}
  {h' : HB d J} {X Y : Finset (RC d J)} {a : ℝ × Ac d}

structure Normal (Ω : Pl d → ℝ → Prop) (h : HB d J) (G : Finset (MkB d J)) : Prop where
  cons : Cons h.1 Ω
  seam : ∀ x, Ω x 0 → vl h.1 x J = h.1.1.2.1 x
  clean : ∀ a ∈ acs h.1, ∀ v ∈ uo a.2, Ω v.1 a.1 →
    ¬ charged a.2 ∧ (isMk a.2 = true → a ∈ unB G)
  units : ∀ a ∈ unB G, ∀ v ∈ uo a.2, Ω v.1 a.1 → a ∈ acs h.1

omit [NeZero J] in
theorem Normal.sub (u : Normal Ω h G) (s : ∀ x t, Ω' x t → Ω x t)
    (k : ∀ a : ℝ × Ac d, ∀ v ∈ uo a.2, Ω' v.1 a.1 → (a ∈ unB G ↔ a ∈ unB A)) : Normal Ω' h A := by
  refine ⟨fun i x p e b => u.cons i x p e (s _ _ b),fun x b => u.seam x (s _ _ b),?_,?_⟩
  · intro a ha v hv b
    obtain ⟨x,y⟩ := u.clean a ha v hv (s _ _ b)
    exact ⟨x,fun m => (k _ _ hv b).mp (y m)⟩
  exact fun a ha v hv b => u.units _ ((k _ _ hv b).mpr ha) v hv (s _ _ b)

theorem Normal.refill (u : Normal Ω h ∅) (r : Refill Q h G h') (hl : Q.len < J) :
    Normal Ω h' G := by
  let ω := h.1
  let ω' := h'.1
  have hc : Can J ω := h.2
  have hc' : Can J ω' := h'.2
  have b : SameE Q J ω ω' := r.same
  refine ⟨?_,?_,?_,fun a ha _ _ _ => r.marked.2 a ha⟩
  · intro i x p hp hw
    by_cases hx : inS Q x ∧ inT Q J (ω'.2 i)
    · exact r.kin.1 i x p hp hx
    have ha : (tu (ω'.1.2.2 i) x).isSome = true := by rw [show tu (ω'.1.2.2 i) x = some p from hp];rfl
    obtain ⟨j,hj⟩ := mem_acs'.mp ((b.act _ (ext_act ha hx)).mpr (mem_acs'.mpr ⟨i,rfl⟩))
    have e1 : ω.2 j = ω'.2 i := congrArg Prod.fst hj
    have e2 : ω.1.2.2 j = ω'.1.2.2 i := congrArg Prod.snd hj
    have c : Cons ω Ω := u.cons
    have t := c j x p (by rw [e2];exact hp) (by rw [e1];exact hw)
    rw [e1] at t
    exact (ext_vl hl hc hc' b (hc'.tm i).1.le ((Exp_iff Q hl x (hc'.tm i).1 (hc'.tm i).2).mp hx)).2.symm.trans t
  · intro x hx
    by_cases s : FH.PA.seam Q J x
    · exact r.kin.2.2 x s
    have eJ : Exp Q J x J := by
      by_cases hS : inS Q x
      · refine .inr ?_; rw [if_neg fun q => s ⟨hS,q⟩]; exact .inr (mdR_pos _).2
      · exact .inl hS
    exact ((ext_vl hl hc hc' b (Nat.cast_nonneg J) eJ).1.symm.trans (u.seam x hx)).trans (b.wd x s)
  intro a ha v hv hv'
  by_cases i : inA Q J a
  · refine ⟨free_of_in r.free ha i,?_⟩
    obtain ⟨j,rfl⟩ := mem_acs'.mp ha
    exact r.marked.1 j i
  obtain ⟨q,n⟩ := u.clean _ ((b.act a i).mpr ha) _ hv hv'
  exact ⟨q,fun hm => by simpa [unB] using n hm⟩

#print axioms Normal.refill
end FH.CY
