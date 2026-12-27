/-
FH.S8_Prog. Five free events suffice before each prescription,
and five per site after the final one. The expensive final sweep
is in the last gap, which is protected by the plane test.
-/
import FH.S8_Sweep
import FH.R7_D4b
noncomputable section
namespace FH.S8
open FH FH.R7
variable {R : Finset Site} {D : ℕ}

theorem prog (h : FH.R7.Rect R D) (v : Word) : ∀ (as : List (ℝ × Unit1)) (w : Word),
    (∀ q ∈ as, q.2.x ∈ R) → parity R w + sp as = parity R v → (∀ x ∉ R, w x = v x) →
    ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some v ∧
      (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ 5 * as.length + 5 * R.card ∧
      Szt 5 (5*R.card) L r
  | [],w,_,p,o => by
    simp [sp] at p
    obtain ⟨L,t,l,r,g⟩ := finish h p o
    exact ⟨L, [], rfl, by rw [g]; rfl, by simpa [evs] using t,by simpa [evs] using r,l⟩
  | a::l,w,u,p,o => by
    have x := u a List.mem_cons_self
    obtain ⟨y,hy,ad⟩ := has_nbr h x
    obtain ⟨w',r,e⟩ := S8.prep x hy ad w a.2.a
    let t := Function.update w' a.2.x a.2.a'
    have hp : parity R t = parity R w + a.2.dpar := by
      unfold t;rw [(count_upd x _).2, r.par, e];rfl
    have hv : parity R t + sp l = parity R v := by
      rw [hp,← p]; simp only [sp,List.map_cons,List.sum_cons]; ring
    have ho : ∀ z ∉ R, t z = v z := by
      intro z hz
      have ne : z ≠ a.2.x := fun eq => hz (eq.symm ▸ x)
      unfold t
      rw [Function.update_of_ne ne,r.out hz,o z hz]
    obtain ⟨M,s,d1,d2,d3,d4,d5⟩ := prog h v l t (fun q hq => u q (List.mem_cons_of_mem _ hq)) hv ho
    obtain ⟨L,t',b,k,g⟩ := r
    refine ⟨L,(tm a,M)::s,by simp [d1], ?_,?_,?_,b,d5⟩
    · rw [g]
      simp only [Option.bind_some,goA,tm,runUnits,Unit1.app,e,if_true]
      exact d2
    · rw [evs_cons]
      intro j hj
      exact (List.mem_append.mp hj).elim (t' _) (d3 _)
    · rw [evs_cons,pins_append,List.length_cons,Nat.mul_succ];omega

theorem plan (h : FH.R7.Rect R D) (c : 1 ≤ R.card) (v : Word) (as : List (ℝ × Unit1))
    (w : Word) (i : ∀ q ∈ as, q.2.x ∈ R) (p : parity R w + sp as = parity R v) :
    ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some (pat R w v) ∧
      (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ 5 * as.length + 5 * R.card ∧
      Sz (5*R.card) (5*R.card) 5 (5*R.card) L r := by
  obtain ⟨L,r,d1,d2,d3,d4,d5⟩ := S8.prog h (pat R w v) as w i (by rw [parity_pat]; exact p)
    (fun x hx => by simp [pat,hx])
  refine ⟨L,r,d1,d2,d3,d4,?_⟩
  cases r with
  | nil => exact d5
  | cons a t => exact ⟨d5.1.trans (by omega),d5.2⟩

#print axioms plan
end FH.S8
