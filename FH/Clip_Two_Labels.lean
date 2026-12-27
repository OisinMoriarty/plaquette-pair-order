/-
The new potentials and the residual labels, rate 0 bounds on S₀ only.
-/
import FH.Clip_Two_Pass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CYK
open FH.CY FH.C Classical FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}
variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n} {S₀ : M.Hist → Prop}

variable {u : Pass D S₀ g δ B R c₀ ε W j y U V F F'} {θ : L.Θ} {θ' : L'.Θ}

theorem AtLabel.trials (r : AtLabel u L L') (p : D.good (M.B L.anchor (4*R)) ω G)
    (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖(∫ q, ∑ i, GAi U L y q i ω G ∂M.trLaw L.anchor R (M.nT g R)) -
      ∫ q, ∑ i, GAi V L' y q i ω G ∂M.trLaw L'.anchor R (M.nT 0 R)‖ ≤ L.A * fee B δ 9 := by
  rw [←u.frame.stable.nT,←r.link.anchor]
  obtain ⟨h,t⟩ := u.side.trial L.anchor
  have a : TrC (M.trLaw L.anchor R (M.nT g R)) (M.trLaw L.anchor R (M.nT g R))
      (fun x z => x = z ∧ TCl L.anchor R x) := law_diag (t.mono fun _ s => ⟨rfl,s⟩)
  refine law_bound a (mul_nonneg r.left.pos (u.frame.nonneg _))
    (r.act.sum ω G _).aestronglyMeasurable (r.act'.sum ω G _ (u.clean p)).aestronglyMeasurable ?_
  rintro q _ ⟨rfl,hq⟩
  exact u.frame.fin r.left.pos u.side.n (fun i => r.ratio hq i p off)

theorem AtLabel.ga (r : AtLabel u L L')
    (p : ¬M.has (M.B L.anchor (4*R)) G → D.good (M.B L.anchor (4*R)) ω G) :
    ‖GA U L R y ω G - GA V L' R y ω G‖ ≤ L.A * fee B δ 9 := by
  by_cases v : M.has (M.B L.anchor (4*R)) G
  · simpa only [GA,excl,←r.link.anchor,if_pos v,sub_zero,norm_zero]
      using mul_nonneg r.left.pos (u.frame.nonneg 9)
  have v' : ¬M.has (M.B L'.anchor (4*R)) G := r.link.anchor ▸ v
  simpa only [GA,excl,if_neg v,if_neg v'] using r.trials (p v) v

def Pass.inc (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') : PairP D (fee B δ 10) y (Vpot U F R W j) (Vpot V F' R W j) where
  e := u.fam.el W
  S i := congrArg (fun a => M.B a (4*R)) (u.fam.lab i.1).anchor
  b i := (F.lab i.1).A * fee B δ 9
  nonneg i := mul_nonneg (u.side.lab i.1).pos (u.frame.nonneg 9)
  sum := u.side.sum.mul_right _
  bound := by
    change (∑' i : Eligible F W, (F.lab i.1).A * fee B δ 9) ≤ _
    rw [tsum_mul_right,fee_succ _ _ 9,mul_comm (fee B δ 9)]
    exact mul_le_mul_of_nonneg_right u.side.cost (u.frame.nonneg 9)
  val i _ _ p := (u.eligible i.1 i.2).ga p

def Pass.newPotential (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') : PairP D (fee B δ 16) y (U.add (Vpot U F R W j))
    (V.add (Vpot V F' R W j)) :=
  (u.potential.plus u.inc).grow ((add_le_add (u.frame.grow 10) le_rfl).trans
    ((u.frame.split 10).trans (u.frame.mono (by decide : 10+1 ≤ 16))))

theorem Pass.residual (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (t : TC M a R Q) (k : D.good (M.B a (32*R)) ω G) :
    ‖resF U F R W j Q y ω G - resF V F' R W j Q y ω G‖ ≤ fee B δ 11 := by
  have q : ∀ i, ¬Disjoint ((Vpot U F R W j).sup i) (M.cells Q) →
      (Vpot U F R W j).sup i ⊆ M.B a (32*R) := by
    intro i h
    exact u.side.geom.far (F.lab i.1).anchor a fun r => h (Disjoint.mono_right t.sub r)
  unfold resF
  rw [sub_sub_sub_cancel_left,norm_sub_rev,fee_succ _ _ 10]
  refine u.frame.exp_compare (by rw [norm_neg];exact u.side.add t _ _)
    (by rw [norm_neg];exact u.ref.add t _ _ (u.clean k)) ?_
  simpa only [neg_sub_neg,norm_sub_rev] using u.inc.on q k

theorem AtLabel.dummy (r : AtLabel u L L')
    (p : ¬M.has (M.B L.anchor (4*R)) G → D.good (M.B L.anchor (4*R)) ω G) :
    ‖GA U L R y ω G - GA V L' R y ω G‖ ≤ dA R c₀ L * (L.m * fee B δ 16) := by
  have k : 0 ≤ dA R c₀ L := (norm_nonneg _).trans (r.act.ga ω G)
  exact (r.ga p).trans ((u.frame.reduce r.act.ratio 9).trans
    (u.frame.record k r.left.m (by decide)))

theorem AtLabel.short (r : AtLabel u L L') {f h : ℂ}
    (p : ‖f-h‖ ≤ L.A * (L.m * δ)) : ‖f-h‖ ≤ L.A * fee B δ 1 := by
  rw [fee_succ _ _ 0,fee_zero,mul_comm δ B]
  exact p.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right r.act.m u.frame.d0) r.left.pos)

theorem Pass.sub (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (a : M.Pt) :
    M.B a (4*R) ⊆ M.B a (32*R) := u.side.geom.mono _ _ _ (by linarith [u.frame.R0])

theorem AtLabel.in32 (r : AtLabel u L L') :
    L.S ⊆ M.B L.anchor (32*R) := (u.in4 r).trans (u.sub _)

theorem AtLabel.dummyPair (r : AtLabel u L L')
    (i : Eligible F W) (i' : Eligible F' W)
    (l : F.lab i.1 = L) (l' : F'.lab i'.1 = L') :
    Pair D (fee B δ 16) y false
      (Particle.asLabel U F R W c₀ (.inr i)) (Particle.asLabel V F' R W c₀ (.inr i')) := by
  subst L L'
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,r.link.m,r.link.dAeq,
    dummy_pos r.left,fun _ _ => True,Equiv.refl Empty,TrC.unit,
    ⟨fun k => Empty.elim k,fun k => Empty.elim k,fun k => Empty.elim k⟩,
    fun _ _ _ => ⟨rfl,?_⟩⟩
  intro _ _ _ ω G p _
  change ‖-GA U (F.lab i.1) R y ω G - -GA V (F'.lab i'.1) R y ω G‖ ≤ _
  rw [neg_sub_neg,norm_sub_rev]
  exact r.dummy fun _ => D.sub (u.sub _) p

theorem AtLabel.dummySlot (r : AtLabel u L L') (t : TCl L.anchor R q)
    (i : Fin n) (p : D.good (M.B L.anchor (32*R)) ω G)
    (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖GAi U L y q i ω G * resF U F R W j (q.2 i) y ω G -
      GAi V L' y q i ω G * resF V F' R W j (q.2 i) y ω G‖ ≤ L.A * fee B δ 13 :=
  u.frame.product r.left.pos (r.act.slot t i ω G off) (r.ratio t i (D.sub (u.sub _) p) off)
    (u.ref.res (t i) _ _ (u.clean p)) (u.residual (t i) p)

theorem AtLabel.dummySum (r : AtLabel u L L') (t : Twin L.anchor R q q')
    (nn : (n:ℝ) ≤ B) (p : D.good (M.B L.anchor (32*R)) ω G) :
    ‖CY.dummySum U F L R W j y ω G q - CY.dummySum V F' L' R W j y ω G q'‖ ≤
      L.A * fee B δ 14 := by
  obtain ⟨l,e,t⟩ := t
  subst m
  rw [←eq_of_heq e]
  unfold CY.dummySum excl
  rw [←r.link.anchor]
  split
  · rw [sub_zero,norm_zero];exact mul_nonneg r.left.pos (u.frame.nonneg _)
  next off =>
    rw [neg_sub_neg,norm_sub_rev]
    exact u.frame.fin r.left.pos nn (fun i => r.dummySlot t i p off)

theorem AtLabel.dummyResidual (r : AtLabel u L L') :
    Pair D (fee B δ 16) y true (dumRes U F R W j c₀ ε L) (dumRes V F' R W j c₀ ε L') := by
  have c := u.frame
  have tr := u.side.trial L.anchor
  have b : 0 ≤ dA R c₀ L * ε := mul_nonneg (dummy_pos r.left) c.ε0
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,
    congrArg (·+W) r.link.m,congrArg (·*ε) r.link.dAeq,b,
    Twin L.anchor R,Equiv.refl Empty,
    trial_law r.link.anchor rfl c.stable.nT tr.1 tr.2,
    ⟨fun k => Empty.elim k,fun k => Empty.elim k,fun k => Empty.elim k⟩,
    fun _ _ h => ⟨rfl,?_⟩⟩
  intro _ _ _ ω G p _
  have m1 : 1 ≤ L.m + W := r.left.m.trans (Nat.le_add_right _ _)
  exact (r.dummySum h u.side.n p).trans ((c.reduce r.act.ratio 14).trans
    ((c.resize (dummy_pos r.left) 15).trans (c.record b m1 le_rfl)))

theorem AtLabel.marked (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (p : D.good (M.B L.anchor (32*R)) ω G)
    (k : Only (M:=M) (M.B L.anchor (32*R)) G (L.marks θ.1)) :
    ‖L.f ω G θ.1 θ.2 y - L'.f ω G θ'.1 θ'.2 y‖ ≤ L.A * (L.m * δ) :=
  h.2.2 _ _ (D.sub r.in32 p) (k.sub r.in32 (r.left.inside _))

theorem AtLabel.zero (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (b : ¬D.balanced (L.marks θ.1)) (ω : M.Hist) (hK : S₀ ω) (G : ML M) :
    L.f ω G θ.1 θ.2 y = 0 ∧ L'.f ω G θ'.1 θ'.2 y = 0 :=
  ⟨by_contra fun k => b (r.left.balanced _ _ _ _ k),
    by_contra fun k => b (h.1.symm ▸ r.right.balanced _ _ _ _ hK k)⟩

theorem AtLabel.failed (r : AtLabel u L L') :
    Pair D (fee B δ 16) y true (C.failed R W L) (C.failed R W L') := by
  have c := u.frame
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,
    congrArg (·+W) r.link.m,r.link.A,r.left.pos,Compared D δ y L L',
    Equiv.refl Unit,r.link.samples r.left,
    ⟨fun _ => r.link.anchor,fun _ => rfl,fun _ => c.stable.nT⟩,
    fun θ θ' h => ⟨h.1,?_⟩⟩
  intro s s' t ω G p k
  have fee0 := mul_nonneg r.left.pos
    (mul_nonneg (Nat.cast_nonneg (L.m+W)) (c.nonneg 16))
  change ‖L.f ω G θ.1 θ.2 y * (M.fail g (s ()) ω G : ℂ) -
    L'.f ω G θ'.1 θ'.2 y * (M.fail 0 (s' ()) ω G : ℂ)‖ ≤ L.A * ((L.m + W : ℕ) * fee B δ 16)
  by_cases b : D.balanced (L.marks θ.1)
  · have d := r.deeps θ
    have v := c.failures (a:=L.anchor) (t ()) (D.sub (u.sub _) p)
      (d.sub u.side.geom.mono c.R0 (k rfl)) d b
    change M.fail g (s ()) ω G = M.fail 0 (s' ()) ω G at v
    rw [v,←sub_mul,norm_mul]
    have z : ‖(M.fail 0 (s' ()) ω G : ℂ)‖ ≤ 1 := by
      rcases R6.fail01 (g:=0) (s' ()) ω G with l|l <;> simp [l]
    refine (mul_le_of_le_one_right (norm_nonneg _) z).trans ((r.marked h p (k rfl)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.cast_le.mpr (Nat.le_add_right _ _)) (c.grow 16) c.d0 (Nat.cast_nonneg _))
      r.left.pos
  obtain ⟨l,w⟩ := r.zero h b ω (u.clean p) G
  simpa only [l,w,zero_mul,sub_zero,norm_zero] using fee0

theorem AtLabel.trueSlot (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : TCl L.anchor R q) (i : Fin n)
    (p : D.good (M.B L.anchor (32*R)) ω G)
    (k : Only (M:=M) (M.B L.anchor (32*R)) G (L.marks θ.1)) :
    ‖L.f ω G θ.1 θ.2 y * (chooseAt g q i ω G * resF U F R W j (q.2 i) y ω G) -
      L'.f ω G θ'.1 θ'.2 y * (chooseAt 0 q i ω G * resF V F' R W j (q.2 i) y ω G)‖ ≤
        L.A * fee B δ 13 := by
  have c := u.frame
  by_cases b : D.balanced (L.marks θ.1)
  · have d := r.deeps θ
    have k' := d.sub u.side.geom.mono c.R0 k
    have f := D.sub (u.sub _) p
    have e : chooseAt g q i ω G = chooseAt 0 q i ω G := by
      unfold chooseAt
      rw [c.indicators t f k' d b i,c.before t f k' d b i]
    rw [e,mul_left_comm,mul_left_comm (L'.f _ _ _ _ _),←mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (choose_le _ _ _ _ _)).trans ?_
    exact c.product r.left.pos ((h.2.1 _ _).trans (le_mul_of_one_le_right r.left.pos c.B1))
      ((r.short (r.marked h p k)).trans (mul_le_mul_of_nonneg_left
        (c.mono (by decide : 1 ≤ 8)) r.left.pos))
      (u.ref.res (t i) _ _ (u.clean p)) (u.residual (t i) p)
  obtain ⟨l,w⟩ := r.zero h b ω (u.clean p) G
  simpa only [l,w,zero_mul,sub_zero,norm_zero] using mul_nonneg r.left.pos (c.nonneg 13)

theorem AtLabel.trueSum (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : Twin L.anchor R q q') (nn : (n:ℝ) ≤ B)
    (p : D.good (M.B L.anchor (32*R)) ω G)
    (k : Only (M:=M) (M.B L.anchor (32*R)) G (L.marks θ.1)) :
    ‖CY.trueSum U F L R W j y ω G θ q - CY.trueSum V F' L' R W j y ω G θ' q'‖ ≤
      L.A * fee B δ 14 := by
  obtain ⟨l,e,t⟩ := t
  subst m
  rw [←eq_of_heq e]
  unfold CY.trueSum
  rw [Finset.mul_sum,Finset.mul_sum]
  exact u.frame.fin r.left.pos nn (fun i => r.trueSlot h t i p k)

theorem AtLabel.trueResidual (r : AtLabel u L L') :
    Pair D (fee B δ 16) y true (trueRes U F R W j ε L) (trueRes V F' R W j ε L') := by
  have c := u.frame
  have tr := u.side.trial L.anchor
  have b : 0 ≤ L.A * ε := mul_nonneg r.left.pos c.ε0
  obtain ⟨s,e,a,sh,f⟩ := r.link.law
  have k := (law_trim a r.left.norm (ae_of_all _ fun _ => trivial)).prod
    (trial_law r.link.anchor rfl c.stable.nT tr.1 tr.2)
  refine ⟨congrArg (fun a => M.B a (32*R)) r.link.anchor,
    congrArg (·+W) r.link.m,congrArg (·*ε) r.link.A,b,_,e,k,
    ⟨sh.x,sh.r,sh.n⟩,?_⟩
  intro θ θ' h
  obtain ⟨m,d⟩ := f _ _ h.1.1
  refine ⟨m,?_⟩
  intro t t' v ω G p b'
  have a : Compared D δ y L L' (θ.1,t) (θ'.1,t') :=
    ⟨m,h.1.2.1 _ (Flags.slots (L:=L) (L':=L') v),fun ω G z d' => d _ _ v ω G z fun _ => d'⟩
  have m1 : 1 ≤ L.m + W := r.left.m.trans (Nat.le_add_right _ _)
  exact (r.trueSum a h.2 u.side.n p (b' rfl)).trans
    ((c.resize r.left.pos 14).trans (c.record b m1 (by decide)))

end FH.CYK
