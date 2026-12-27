/-
Weights of a moved marked configuration at zero field. The endpoint
signs telescope round the seam. Crossed letters have factor zero.
-/
import FH.P84S_Config
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.CY.GT MeasureTheory
noncomputable section
namespace FH.P84S
namespace Motion
variable {m : Motion} {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
    {ω : (Ysy b ε hor n).Ω}
local notation "𝐘" => Ysy b ε hor n

theorem vertex_at (ω : (Ysy b ε hor n).Ω) (k : Fin ω.1.1) :
    (m.config ω).1.2.1 k = m.atom (ω.1.2.1 (m.turnFin _ k)) := rfl

theorem before_after (hv : Valid true ω) (k : Fin ω.1.1) (x : Sl n) :
    (stk (m.config ω).1.2.1 (m.config ω).1.2.2 k (m.mv x) =
      if m.t.rev then stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 ((m.turnFin _ k).val+1) x
      else stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 (m.turnFin _ k) x) := by
  cases r : m.t.rev
  · rw [stack_keep r,turnFin,if_neg (show ¬(m.t.rev = true) by simp [r]),if_neg (by simp)]
  · rw [stack_turn r hv _ k.isLt.le,turnFin,if_pos r,if_pos rfl]
    congr 1
    have := k.isLt
    rw [Fin.val_rev]; omega

theorem install_turn (hv : Valid true ω) (k : Fin ω.1.1) (a : Sl n → b.Λ) :
    install (m.config ω) k (m.shift a) = m.shift (install ω (m.turnFin _ k) a) := by
  funext y
  obtain ⟨x,rfl⟩ : ∃ x, m.mv x = y := ⟨m.mv y,m.mv_mv y⟩
  rw [shift_at]
  unfold install
  rw [vertex_at]
  by_cases hx : x ∈ (𝐘).X (ω.1.2.1 (m.turnFin _ k)).1
  · rw [if_pos hx,if_pos ((support' _ x).mpr hx),shift_at]
  · rw [if_neg hx,if_neg (fun h => hx ((support' _ x).mp h)),before_after hv]
    split
    · rw [stk]
      dsimp only
      rw [dif_pos (m.turnFin _ k).isLt,if_neg hx]
    · rfl

theorem fromS_turn (hv : Valid true ω) (k : Fin ω.1.1) :
    fromS (m.config ω) k = m.shift (if m.t.rev then intoS ω (m.turnFin _ k)
      else fromS ω (m.turnFin _ k)) := by
  unfold fromS intoS
  rw [vertex_at]
  unfold atom
  dsimp only
  split <;> exact install_turn hv _ _

theorem intoS_turn (hv : Valid true ω) (k : Fin ω.1.1) :
    intoS (m.config ω) k = m.shift (if m.t.rev then fromS ω (m.turnFin _ k)
      else intoS ω (m.turnFin _ k)) := by
  unfold fromS intoS
  rw [vertex_at]
  unfold atom
  dsimp only
  split <;> exact install_turn hv _ _

attribute [local irreducible] sit Lt.mat

theorem letter_entry (hD : D.Good) (l : Lt (FHG.tor n)) (β α : Sl n → b.Λ) :
    (l.skew = false →
      sit b (FHG.tor n) ((m.letter l).mat D ε hor) (m.shift (n:=n) β) (m.shift (n:=n) α) =
        AR.sg (supportSign (s:=FHG.tor n) b (m.fold n).e β +
          supportSign (s:=FHG.tor n) b (m.fold n).e α) *
          (if m.t.rev then sit b (FHG.tor n) (l.mat D ε hor) α β
            else sit b (FHG.tor n) (l.mat D ε hor) β α)) ∧
    ‖sit b (FHG.tor n) ((m.letter l).mat D ε hor) (m.shift (n:=n) β) (m.shift (n:=n) α)‖ =
      ‖if m.t.rev then sit b (FHG.tor n) (l.mat D ε hor) α β
        else sit b (FHG.tor n) (l.mat D ε hor) β α‖ := by
  have h := (m.fold n).entry (l:=l) (ε:=ε) (hor:=hor) m.t.rev hD β α
  have e : ∀ γ : Sl n → b.Λ, relocate (m.fold n).e γ = m.shift γ := fun _ => rfl
  erw [e,e] at h
  exact h

theorem price_turn (hD : D.Good) (k : Fin ω.1.1) :
    priceVertex (m.config ω) k = priceVertex ω (m.turnFin _ k) := by
  unfold priceVertex
  rw [vertex_at]
  generalize ω.1.2.1 (m.turnFin _ k) = w
  obtain ⟨l,α,β⟩ := w
  have sk : (m.letter l).skew = l.skew := (m.fold n).turn_skew _
  have dg : (m.letter l).deg = l.deg := (m.fold n).turn_deg _
  have e : ‖sit b (FHG.tor n) ((m.letter l).mat D ε hor)
      (if m.t.rev then m.shift (n:=n) α else m.shift (n:=n) β) (if m.t.rev then m.shift (n:=n) β else m.shift (n:=n) α)‖ =
      ‖sit b (FHG.tor n) (l.mat D ε hor) β α‖ := by
    cases r : m.t.rev
    · have h := (letter_entry (m:=m) (ε:=ε) (hor:=hor) hD l β α).2
      simpa only [r,Bool.false_eq_true,if_false] using h
    · have h := (letter_entry (m:=m) (ε:=ε) (hor:=hor) hD l α β).2
      simpa only [r,if_true] using h
  dsimp only [atom,Ysy]
  rw [sk,dg]
  split <;> simp only [norm_mul] <;> rw [e]

theorem signed_turn (hD : D.Good) (hv : Valid true ω) (k : Fin ω.1.1)
    (hs : (ω.1.2.1 (m.turnFin _ k)).1.skew = false) :
    signedVertex (m.config ω) 0 k =
      AR.sg (supportSign (s:=FHG.tor n) b (m.fold n).e (intoS ω (m.turnFin _ k)) +
        supportSign (s:=FHG.tor n) b (m.fold n).e (fromS ω (m.turnFin _ k))) *
        signedVertex ω 0 (m.turnFin _ k) := by
  have f := full_entry hD (valid (m:=m) hv) k
  have g := full_entry hD hv (m.turnFin _ k)
  rw [intoS_turn hv,fromS_turn hv,vertex_at] at f
  change sit b (FHG.tor n) ((m.letter _).mat D ε hor) _ _ = _ at f
  rw [(letter_entry (m:=m) hD _ _ _).1 hs] at f
  have e : AR.sg (supportSign (s:=FHG.tor n) b (m.fold n).e (intoS ω (m.turnFin _ k)) +
        supportSign (s:=FHG.tor n) b (m.fold n).e (fromS ω (m.turnFin _ k))) *
      (AR.sg (sgnv ω (m.turnFin _ k)) * sit b (FHG.tor n)
        ((ω.1.2.1 (m.turnFin _ k)).1.mat D ε hor)
        (ω.1.2.1 (m.turnFin _ k)).2.2 (ω.1.2.1 (m.turnFin _ k)).2.1) =
      AR.sg (sgnv (m.config ω) k) * sit b (FHG.tor n)
        ((m.letter (ω.1.2.1 (m.turnFin _ k)).1).mat D ε hor)
        ((m.config ω).1.2.1 k).2.2 ((m.config ω).1.2.1 k).2.1 := by
    rw [← g]
    refine Eq.trans ?_ f
    cases m.t.rev
    · rfl
    · simp only [if_true]
      rw [add_comm]
  have fy0 : ∀ l : Lt (FHG.tor n), l.skew = false → Lt.fy 0 l = 1 := fun l h => by
    simp [Lt.fy,h]
  have hs' : (m.letter (ω.1.2.1 (m.turnFin _ k)).1).skew = false :=
    ((m.fold n).turn_skew _).trans hs
  unfold signedVertex
  rw [fy0 _ hs]
  have lk : ((m.config ω).1.2.1 k).1 = m.letter (ω.1.2.1 (m.turnFin _ k)).1 := rfl
  rw [lk,fy0 _ hs']
  linear_combination (-(D.τ:ℂ)) * e

theorem product_turn (hD : D.Good) (hv : Valid true ω) :
    ∏ k, signedVertex (m.config ω) 0 k = ∏ i, signedVertex ω 0 i := by
  by_cases h : ∃ i, (ω.1.2.1 i).1.skew = true
  · obtain ⟨i,hi⟩ := h
    have z : ∀ (ν : (Ysy b ε hor n).Ω) (j : Fin ν.1.1), (ν.1.2.1 j).1.skew = true →
        signedVertex ν 0 j = 0 := fun ν j hj => by simp [signedVertex,Lt.fy,hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (z ω i hi)]
    refine Finset.prod_eq_zero (Finset.mem_univ (m.turnFin ω.1.1 i)) (z _ _ ?_)
    rw [vertex_at,turnFin_twice]
    exact ((m.fold n).turn_skew _).trans hi
  · have h : ∀ i, (ω.1.2.1 i).1.skew = false := fun i => by
      cases e : (ω.1.2.1 i).1.skew
      · rfl
      · exact (h ⟨i,e⟩).elim
    let F := fun i => AR.sg (supportSign (s:=FHG.tor n) b (m.fold n).e (intoS ω i) +
        supportSign (s:=FHG.tor n) b (m.fold n).e (fromS ω i)) * signedVertex ω 0 i
    have a : ∏ k, signedVertex (m.config ω) 0 k = ∏ k : Fin ω.1.1, F (m.turnFin _ k) :=
      Finset.prod_congr rfl fun k _ => signed_turn (m:=m) (ω:=ω) hD hv k (h _)
    have c := Equiv.prod_comp (m.turnEquiv ω.1.1) F
    rw [a]
    refine c.trans ?_
    unfold F
    rw [Finset.prod_mul_distrib,sign_loop hD hv,one_mul]

theorem prices_turn (hD : D.Good) :
    ∏ k, priceVertex (m.config ω) k = ∏ i, priceVertex ω i := by
  have a : ∏ k, priceVertex (m.config ω) k = ∏ k : Fin ω.1.1, priceVertex ω (m.turnFin _ k) :=
    Finset.prod_congr rfl fun k _ => price_turn (m:=m) (ω:=ω) hD k
  exact a.trans (Equiv.prod_comp (m.turnEquiv ω.1.1) (priceVertex ω))

theorem degree_turn : dtot (m.config ω) = dtot ω :=
  (Finset.sum_congr rfl fun k _ => (m.fold n).turn_deg (l:=(ω.1.2.1 (m.turnFin _ k)).1) _).trans
    (Equiv.sum_comp (m.turnEquiv ω.1.1) (fun i => (ω.1.2.1 i).1.deg))
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.product_turn
#print axioms FH.P84S.Motion.prices_turn
#print axioms FH.P84S.Motion.degree_turn
