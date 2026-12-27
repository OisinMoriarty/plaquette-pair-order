import FH.P84T_Reduce
open scoped ENNReal
noncomputable section
namespace P84T
open FH Classical FH.RiskF FH.T Cut
open FHG.Anchor (Copy)

variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}
  {P : Params} {H : ℝ≥0∞} {lam : Record} {fee : ℝ}

abbrev fixed := FH.W.rkF (K.rkK b₀)

def cutOp (A : Fold d J G) (W : Window G) (Q : Box) (fee : ℝ) : Surgery :=
  ⟨Q,Q,tG (localG A W),fixed,fee⟩

structure Exit (A : Fold d J G) (W : Window G) (Q : Box) (fee : ℝ) : Prop extends Cut A W Q where
  hd : 0 < d
  hj : 0 < J
  good : (cutOp A W Q fee).Valid

theorem exit_of [FHGR.U.Item3] (c : Cut A W Q) (hd : 0 < d) (hj : 0 < J)
    (hc : ∀ e, fee ≤ (G.edge e).charge) (a : Admitted P H Q lam)
    (m : lam.caps.Perm (FHG.capsOf actual Q (localG A W))) :
    Exit A W Q fee := by
  refine ⟨c,hd,hj,Surgery.of_adm _ ((T.U.graphOk_iff Q _).mp (A.graph_ok W c.cover))
    ⟨Finset.Subset.refl _,le_rfl,le_rfl⟩ (fun i => hc (W.src i).2)
    (FH.W.rankOk_of (K.rkK_ok _)) a ?_⟩
  change lam.caps.Perm (FH.capsOf fixed Q (tG (localG A W)))
  rwa [T.capsOf_eq]

def cap (A : Fold d J G) (W : Window G) (Q : Box) (i : Fin W.size) :=
  T.sN ((cutOp A W Q 0).inc i)

namespace Exit
variable (X : Exit A W Q fee) {i k : Fin W.size}
  (ci : FHG.Crossing Q (localG A W) i)

theorem cap_eq (i : Fin W.size) :
    T.tN (cap A W Q i) = (cutOp A W Q fee).inc i :=
  T.tN_sN _

theorem at_cross (ci : FHG.Crossing Q (localG A W) i) :
    Crossing Q (tG (localG A W)) i := by rw [T.cross_eq];exact ci

theorem cap_phys (i : Fin W.size) :
    ∃ x u l r j, cap A W Q i = .phys x u l r 0 (some j) := ⟨_,_,_,_,_,rfl⟩

include X ci

theorem cap_inside : (cap A W Q i).In Q := by
  rw [← T.tN_In,cap_eq (fee:=fee)]
  exact X.good.inside i (at_cross ci)

theorem cap_legal : Legal (cap A W Q i) := by
  refine ⟨Or.inl rfl,fun j h => ?_⟩
  injection h with h
  subst j
  exact ⟨X.good.near i (at_cross ci),rfl⟩

theorem cap_separate (ck : FHG.Crossing Q (localG A W) k)
    (hs : (reduce d J (cap A W Q i)).site = (reduce d J (cap A W Q k)).site)
    (ht : (reduce d J (cap A W Q i)).time = (reduce d J (cap A W Q k)).time) : i = k := by
  have a := small_sep X.small (X.cap_inside ci) (X.cap_inside ck) hs ht
  rw [← T.tN_time,← T.tN_time (cap A W Q k),cap_eq (fee:=fee),cap_eq (fee:=fee)] at a
  exact X.good.sep _ _ (at_cross ci) (at_cross ck) a

theorem cap_flow :
    (cap A W Q i).dn =
      (if hit d J Q (tip G (W.src i).2 true) then (G.edge (W.src i).2).ne else -(G.edge (W.src i).2).ne) ∧
    (cap A W Q i).dpar = (G.edge (W.src i).2).pe := by
  let S := cutOp A W Q fee
  have w := B.capLetters_spec Q.ph.rev (FH.U.sneF Q S.G i) (S.G.edge i).pe
    (by unfold FH.U.sneF; have p : (S.G.edge i).ne = -1 ∨ (S.G.edge i).ne = 0 ∨ (S.G.edge i).ne = 1 := X.good.host.lab i; split <;> omega)
  rw [X.toCut.images (touching ci) true]
  have a : (S.G.node (S.G.edge i).hd).In Q = (tip (localG A W) i true).In Q :=
    T.tN_In _ _
  unfold FH.U.sneF at w
  rw [← a]
  exact w

theorem cap_end (b : Bool) (h : hit d J Q (tip G (W.src i).2 b)) :
    let o := liftPt d J (W.src i).1 (orig G (W.src i).2 b)
    (cap A W Q i).site = o.1 ∧ |(cap A W Q i).time-o.2| ≤ 1+η/2 ∧
    FHGR.U.EndH (cap A W Q i) o := by
  let S := cutOp A W Q fee
  let v := addr (localG A W) i b
  let o := liftPt d J (W.src i).1 (orig G (W.src i).2 b)
  have c : Crossing S.V S.G i := at_cross ci
  have t : (S.G.node v).In S.V := by
    change (T.tN (tip (localG A W) i b)).In Q
    rw [T.tN_In]
    exact (X.toCut.images (touching ci) b).mp h
  have m : ¬Full S.V S.G i := fun f => c (iff_of_true f.1 f.2)
  have q : v = (S.G.edge i).tl ∨ v = (S.G.edge i).hd := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have u : (S.G.node v).site = o.1 ∧ |(S.G.node v).time-o.2| ≤ 1+η/2 ∧
      FH.U.EndH (S.G.node v) o := by
    obtain ⟨r,s,p,l⟩ := X.good.host.ends i
    obtain ⟨a,k⟩ := X.good.host.hist i
    cases b
    · exact ⟨r,p,a⟩
    · exact ⟨s,l,k⟩
  have g := S.end_legal X.good m q u.1 u.2.1 u.2.2
  unfold Surgery.End Surgery.endpoint at g
  rw [if_pos t,S.at_fresh,if_pos c] at g
  exact g

#print axioms exit_of
#print axioms cap_inside
#print axioms cap_legal
#print axioms cap_separate
#print axioms cap_flow
#print axioms cap_end
end Exit
end P84T
