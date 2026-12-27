import FH.P84T_Initial
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor (Copy)

variable {d J : ℕ} {G : FHG.Graph} {Q : Box}

structure Window (G : FHG.Graph) where
  size : ℕ
  src : Fin size ↪ Copy × Fin G.E

namespace Fold
variable (A : Fold d J G) (W : Window G)

def plan : Plan (Copy × Fin G.N) where
  size := W.size
  node := node (d:=d) (J:=J) (G:=G)
  addr i b := ((W.src i).1 + A.wind (W.src i).2 b,addr G (W.src i).2 b)
  orig i b := liftPt d J (W.src i).1 (orig G (W.src i).2 b)
  n i := (G.edge (W.src i).2).ne
  p i := (G.edge (W.src i).2).pe
  loc i := (G.edge (W.src i).2).locHd
  fee i := (G.edge (W.src i).2).charge

def Covers (Q : Box) : Prop := ∀ (v : Copy × Fin G.N),
  (node (d:=d) (J:=J) (G:=G) v).In Q → ∀ e b, addr G e b = v.2 →
  ∃ i, W.src i = (v.1 - A.wind e b,e)

theorem sum {X : Type} [AddCommMonoid X] (h : A.Covers W Q) (v : Copy × Fin G.N)
    (hv : ((A.plan W).node v).In Q) (b : Bool) (f : Fin G.E → X) :
    (∑ i : Fin W.size, @ite X ((A.plan W).addr i b = v) (Classical.propDecidable _) (f (W.src i).2) 0) =
    ∑ e, if addr G e b = v.2 then f e else 0 := by
  trans ∑ i : Fin W.size, if (A.plan W).addr i b = v then f (W.src i).2 else 0
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases t : (A.plan W).addr i b = v <;> simp [t]
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (W.src i).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd (Finset.mem_filter.mp hi).2⟩
  · intro i hi k hk e
    have t := congrArg Prod.fst ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
    change (W.src i).1 + A.wind (W.src i).2 b = (W.src k).1 + A.wind (W.src k).2 b at t
    dsimp only at e
    rw [e,add_left_inj] at t
    exact W.src.injective (Prod.ext t e)
  · intro e he
    have u := (Finset.mem_filter.mp he).2
    obtain ⟨i,z⟩ := h v hv e b u
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,congrArg Prod.snd z⟩
    simp [plan,z,u]

theorem balance (h : A.Covers W Q) (v : Copy × Fin G.N)
    (hv : ((A.plan W).node v).In Q) : (A.plan W).rule v := by
  have f (b : Bool) := A.sum W h v hv b (fun e => (G.edge e).ne)
  have p (b : Bool) := A.sum W h v hv b (fun e => (G.edge e).pe)
  have a : ((A.plan W).node v).dn - ((A.plan W).node v).src =
      (G.node v.2).dn - (G.node v.2).src ∧ ((A.plan W).node v).dpar = (G.node v.2).dpar := by
    simp only [plan,node]
    cases G.node v.2 <;> exact ⟨rfl,rfl⟩
  have r := A.rule v.2
  refine ⟨(congrArg₂ (· - ·) (f true) (f false)).trans (r.1.trans a.1.symm),?_⟩
  rw [Finset.sum_add_distrib]
  have t := r.2
  rw [Finset.sum_add_distrib] at t
  exact (congrArg₂ (· + ·) (p true) (p false)).trans (t.trans a.2.symm)

theorem end_at (i : Fin W.size) (b : Bool) :
    let e := (W.src i).2
    (A.plan W).node ((A.plan W).addr i b) =
      image d J (W.src i).1 (image d J (A.wind e b) (tip G e b)) :=
  image_add _ _ _

theorem end_valid (i : Fin W.size) (b : Bool) :
    let S := A.plan W
    let x := S.node (S.addr i b)
    x.site = (S.orig i b).1 ∧ |x.time - (S.orig i b).2| ≤ 1 + η/2 ∧
      FHGR.U.EndH x (S.orig i b) := by
  obtain ⟨s,t,k⟩ := A.ends (W.src i).2 b
  dsimp only
  rw [A.end_at W i b,image_site,image_time,s]
  refine ⟨rfl,?_,hist_image _ _ _ k⟩
  change |_ + _ - ((orig G (W.src i).2 b).2 + clock J (W.src i).1)| ≤ _
  rw [add_sub_add_right_eq_sub]
  exact t

theorem single_at (v : Copy × Fin G.N) (x t l r s j)
    (hv : (A.plan W).node v = .phys x t l r s (some j)) :
    ∀ e f b c, (A.plan W).addr e b = v → (A.plan W).addr f c = v → e = f := by
  intro e f b c he hf
  have u : ∃ y u w z n k, G.node v.2 = .phys y u w z n (some k) := by
    simp only [plan,node,image] at hv
    cases h : G.node v.2 with
    | station => rw [h] at hv; contradiction
    | phys y u w z n k =>
      cases k with
      | none => simp [h,slide] at hv
      | some k => exact ⟨y,u,w,z,n,k,rfl⟩
  obtain ⟨_,_,_,_,_,_,q⟩ := u
  obtain ⟨p,rfl⟩ := A.single v.2 _ _ _ _ _ _ q (W.src e).2 (W.src f).2 b c
    (congrArg Prod.snd he) (congrArg Prod.snd hf)
  have z := congrArg Prod.fst (he.trans hf.symm)
  simp only [plan,p,add_left_inj] at z
  exact W.src.injective (Prod.ext z p)

theorem valid (h : A.Covers W Q) : (A.plan W).Valid Q := by
  have k (v : Copy × Fin G.N) : Legal ((A.plan W).node v) :=
    legal_image _ _ (A.legal v.2)
  refine ⟨fun i => A.lab (W.src i).2,?_,A.end_valid W,?_,?_,
    fun v w a b x y => separate v w a b x y A,A.balance W h⟩
  · intro i
    exact FHG.Anchor.kind_translate (A.kind (W.src i).2)
      (space d (W.src i).1) (clock J (W.src i).1)
  · intro v x t l r s b e
    have z := k v; rw [e] at z; exact z.1
  · intro v x t l r s j e
    have z := k v; rw [e] at z
    obtain ⟨p,q⟩ := z.2 j rfl
    exact ⟨p,q,A.single_at W v _ _ _ _ _ _ e⟩

theorem graph_ok (h : A.Covers W Q) : FHGR.U.GraphOk Q (A.plan W).graph :=
  (A.plan W).ok (A.valid W h)

#print axioms sum
#print axioms balance
#print axioms end_valid
#print axioms single_at
#print axioms valid
#print axioms graph_ok
end Fold
end P84T
