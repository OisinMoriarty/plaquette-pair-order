import FH.P84T_Cut
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor (Copy offset)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}
  {c k : Copy} {x y : FHG.Node}

def Origin (d J : ℕ) (x : FHG.Node) :=
  x.site ∈ (FHG.tbox d 1).sites ∧ 0 ≤ x.time ∧ x.time < J

def home (d J : ℕ) (x : FHG.Node) := offset d J (x.site,x.time)
def reduce (d J : ℕ) (x : FHG.Node) := image d J (-home d J x) x

theorem image_zero (x : FHG.Node) : image d J 0 x = x := by
  simpa [image,space,clock] using slide_zero x

theorem recover_image (x : FHG.Node) : image d J (home d J x) (reduce d J x) = x := by
  rw [reduce,← image_add,add_neg_cancel,image_zero]

theorem reduced_site (x : FHG.Node) : (reduce d J x).site = FHG.redT d x.site := by
  rw [reduce,image_site]
  ext <;> simp only [home,offset,space,FHG.redT,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    neg_mul,← sub_eq_add_neg] <;> rw [Int.emod_def,mul_comm]

theorem origin (hd : 0 < d) (hj : 0 < J) (x : FHG.Node) : Origin d J (reduce d J x) := by
  have m : (0:ℤ) < d := by omega
  have p : (0:ℝ) < J := by exact_mod_cast hj
  refine ⟨?_,?_⟩
  · rw [reduced_site,R4.mem_bx]
    exact ⟨⟨Int.emod_nonneg _ m.ne',Int.emod_lt_of_pos _ m⟩,Int.emod_nonneg _ m.ne',Int.emod_lt_of_pos _ m⟩
  simp only [reduce,image_time,clock,home,offset,Prod.snd_neg,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  constructor <;> linarith [(le_div_iff₀ p).mp (Int.floor_le (x.time/J)),
    (div_lt_iff₀ p).mp (Int.lt_floor_add_one (x.time/J))]

theorem origin_unique (u : Origin d J x) (v : Origin d J y)
    (s : (image d J c x).site = (image d J k y).site)
    (t : (image d J c x).time = (image d J k y).time) :
    c = k ∧ x.site = y.site ∧ x.time = y.time := by
  simp only [image_time,image_site,clock,Int.cast_mul,Int.cast_natCast] at s t
  obtain ⟨a,b,r⟩ := spatial_unique u.1 v.1 s
  obtain ⟨l,q⟩ := period_unique u.2 v.2 t
  exact ⟨Prod.ext a (Prod.ext b l),r,q⟩

theorem small_sep (s : Small d J Q) (ux : x.In Q) (uy : y.In Q)
    (e : (reduce d J x).site = (reduce d J y).site)
    (t : (reduce d J x).time = (reduce d J y).time) : x.time = y.time := by
  have z : Near Q (image d J (home d J y) (reduce d J x)) := by
    obtain ⟨p,m,v⟩ := near_self uy
    refine ⟨p,m,?_⟩
    have l : FHG.pt (image d J (home d J y) (reduce d J x)) = FHG.pt y := by
      conv_rhs => rw [← recover_image (J:=J) (d:=d) y]
      simp only [FHG.pt,image_site,image_time,t,e]
    rw [l];exact v
  have u := s _ _ _ (show Near Q (image d J (home d J x) (reduce d J x)) by
    rw [recover_image]; exact near_self ux) z
  have a := congrArg FHG.Node.time (recover_image (d:=d) (J:=J) x)
  have b := congrArg FHG.Node.time (recover_image (d:=d) (J:=J) y)
  rw [image_time,t,u] at a
  rw [image_time] at b
  exact a.symm.trans b

theorem reduced_hit (h : x.In Q) : hit d J Q (reduce d J x) :=
  ⟨home d J x,by rw [recover_image];exact h⟩

theorem end_unshift (c : Copy) (o : Site × ℝ)
    (s : x.site = (liftPt d J c o).1)
    (t : |x.time - (liftPt d J c o).2| ≤ 1 + η/2)
    (v : FHGR.U.EndH x (liftPt d J c o)) :
    let w := image d J (home d J x - c) (reduce d J x)
    w.site = o.1 ∧ |w.time - o.2| ≤ 1 + η/2 ∧ FHGR.U.EndH w o := by
  have r (p : Site × ℝ) : liftPt d J (-c) (liftPt d J c p) = p := by
    ext <;> simp [liftPt,space,clock]
  have m := hist_image (d:=d) (J:=J) x (-c) _ v
  rw [r] at m
  dsimp only
  rw [sub_eq_neg_add,image_add,recover_image]
  refine ⟨?_,?_,m⟩
  · rw [image_site,s]
    exact congrArg Prod.fst (r o)
  · rw [image_time]
    simp only [liftPt,clock,Prod.snd_neg,neg_mul,Int.cast_neg] at t ⊢
    convert t using 2
    ring

#print axioms origin
#print axioms origin_unique
#print axioms small_sep
#print axioms end_unshift
end P84T
