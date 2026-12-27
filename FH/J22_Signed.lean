/- On the lower face the retained half is the second unit of the
   ordinary move. This is the only use of signed conservation here. -/
import FH.J22_Match
import FH.DT_Flux
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


variable {x : Site} {hor : Bool} {a₁ a₂ a₃ a₄ : Letter} {t : ℝ}


variable {g : ℝ → Prop} {y : Action}

def one (W B : Box) (T : Tile) (g : ℝ → Prop) [DecidablePred g] (e : Ev) :=
  ((hv1 W e).filter fun a => decide (a.f = T.f ∧ a.foot ∈ T.region B)).filter
    fun a => decide (g a.t)

lemma ord (ok : ordMove a₁ a₂ a₃ a₄ = true)
    (z : y ∈ hv1 W (t,.move x hor a₁ a₂ a₃ a₄)) :
    y.t = t ∧ - (y.u.dn:ℝ) = sgn y.f * ((a₁.n-a₃.n:ℤ):ℝ) := by
  have u := congrArg (Int.cast (R:=ℝ)) (DT.ord_cons ok)
  push_cast at u
  cases hor <;> simp only [hv1,Bool.false_eq_true,if_false,if_true] at z <;>
    split_ifs at z <;> simp only [List.mem_singleton,List.not_mem_nil] at z <;> try contradiction
  all_goals
    subst y
    simp [sgn,Unit1.dn] <;>
    linarith

lemma solo (p : y ∈ hv1 W e) : hv1 W e = [y] := by
  have h := J15.hv_size W e
  cases a : hv1 W e with
  | nil => simp [a] at p
  | cons a₁ r =>
    rw [a] at p h
    cases r with
    | nil => rw [List.mem_singleton.mp p]
    | cons => simp at h

lemma tick (h : Contact W B T) (u : T.f.temporal = false)
    (nt : e.1 ≠ W.t0) (ok : e.2.ok Q.sites) (V : Box) (g : ℝ → Prop) [DecidablePred g] :
    -(sumDn (one W B T g e):ℝ) =
      sgn T.f * (if g e.1 then ((rect B T).rel V).move V e else 0) := by
  rcases e with ⟨t,p⟩
  cases p with
  | pin => simp [one,sumDn,hv1,Patch.move]
  | move x hor a₁ a₂ a₃ a₄ =>
    rw [transfer h u nt]
    let y := (t,FreeEvent.move x hor a₁ a₂ a₃ a₄)
    by_cases m : J21.hit W (B,T) y
    · rw [if_pos m]
      obtain ⟨v,p,f,r⟩ := m
      change v.f = T.f at f
      change v.foot ∈ T.region B at r
      obtain ⟨tv,dv⟩ := ord ok.2.2 p
      rw [f] at dv
      rw [one,solo p]
      push_cast at dv
      by_cases z : g t <;> simp [f,r,tv,z,sumDn,dv]
    · have z : one W B T g y = [] := by
        unfold one
        refine List.filter_eq_nil_iff.mpr fun v p => False.elim ?_
        obtain ⟨a,b⟩ := List.mem_filter.mp p
        have e := of_decide_eq_true b
        exact m ⟨v,a,e⟩
      rw [if_neg m,z]
      simp [sumDn]

end FH.J22
#print axioms FH.J22.tick
