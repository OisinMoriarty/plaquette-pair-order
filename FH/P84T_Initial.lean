import FH.P84T_Fold
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}

theorem recover {x t : ℝ} {k : ℤ} (h : 0 ≤ x ∧ x < J)
    (e : t = x + k * J) : ⌊t / J⌋ = k := by
  have p : 0 < (J:ℝ) := by linarith
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ p).mpr (by linarith),(div_lt_iff₀ p).mpr (by linarith)⟩

theorem orig_ends (h : FHG.GraphOkT d J G) (e : Fin G.E) (b : Bool) :
    FHG.redT d (orig G e b).1 = (tip G e b).site ∧
    ∃ k : ℤ, (orig G e b).2 = (tip G e b).time + k * J := by
  obtain ⟨a,c,u,v⟩ := h.ends e
  cases b
  · exact ⟨a,u⟩
  · exact ⟨c,v⟩

theorem raw (h : FHG.GraphOkT d J G) (v : Fin G.N) :
    ∀ x t l r s b, G.node v = .phys x t l r s b → b = none := fun _ _ _ _ _ _ e =>
  (h.src v _ _ _ _ _ _ e).1

theorem raw_image (h : FHG.GraphOkT d J G) (v : Fin G.N) (c : Copy) :
    image d J c (G.node v) = FHG.shNode d J c (G.node v) := by
  cases k : G.node v with
  | station => rfl
  | phys x t l r s b =>
    obtain rfl := raw h v _ _ _ _ _ _ k
    simp [image,slide,space,clock,FHG.shNode]; rfl

theorem root_end (h : FHG.GraphOkT d J G) (e : Fin G.E) (b : Bool) :
    let x := image d J (offset d J (orig G e b)) (tip G e b)
    x.site = (orig G e b).1 ∧ x.time = (orig G e b).2 ∧ FHGR.U.EndH x (orig G e b) := by
  obtain ⟨r,k,t⟩ := orig_ends h e b
  have m := recover (h.dom (addr G e b)).2 t
  let c := offset d J (orig G e b)
  have a : (image d J c (tip G e b)).time = (orig G e b).2 := by
    rw [image_time,clock,show c.2.2 = k from m,Int.cast_mul,Int.cast_natCast]
    exact t.symm
  refine ⟨?_,a,?_⟩
  · rw [image_site,← r]
    ext <;> simp only [space,offset,FHG.redT,Prod.fst_add,Prod.snd_add] <;>
      rw [mul_comm,Int.emod_add_mul_ediv]
  · change FHGR.U.EndH (image d J c (G.node (addr G e b))) _
    change (image d J c (G.node (addr G e b))).time = _ at a
    cases z : G.node (addr G e b) with
    | station => rw [z] at a; exact a.symm
    | phys x t l r s p =>
      obtain rfl := raw h _ _ _ _ _ _ _ z
      rw [z] at a; exact a.symm

def initial (h : FHGR.U.GraphOkT d J G) : Fold d J G where
  wind e b := offset d J (orig G e b)
  dom := h.dom
  lab := h.lab
  kind := h.kind
  ends e b := by
    obtain ⟨s,t,u⟩ := root_end h.toGraphOkT e b
    exact ⟨s,by rw [t,sub_self,abs_zero]; unfold η; norm_num,u⟩
  legal v := by
    cases z : G.node v with
    | station => trivial
    | phys x t l r s p =>
      obtain ⟨rfl,q⟩ := h.src v _ _ _ _ _ _ z
      exact ⟨q,by simp⟩
  single v _ _ _ _ _ _ z := by have := raw h.toGraphOkT v _ _ _ _ _ _ z; contradiction
  dist := h.dist
  rule := h.rule
  live := h.noiso

theorem initial_wind (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (e : Fin G.E) (b : Bool) :
    (initial h).wind e b ∈ FHG.cps 1 := by
  cases b
  · exact (nearby h.toGraphOkT p e).1
  · exact (nearby h.toGraphOkT p e).2

#print axioms recover
#print axioms raw_image
#print axioms root_end
#print axioms initial
#print axioms initial_wind
end P84T
