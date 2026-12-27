import FH.P84T_Read
import FH.RF_Geometry
noncomputable section
namespace P84T
open FH Classical FH.RiskF
open FHG.Anchor (Copy Inner)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {x : V3} {u : ℝ}

def Near (Q : Box) (v : FHG.Node) : Prop := ∃ z ∈ Q.set, FHG.pt v ∈ Q3 z 8

def Small (d J : ℕ) (Q : Box) : Prop := ∀ (v : FHG.Node) (c k : Copy),
  Near Q (image d J c v) → Near Q (image d J k v) → c = k

theorem near_self {v : FHG.Node} (m : v.In Q) : Near Q v :=
  ⟨_,inside_set m.1 m.2.1.le m.2.2.le,center_mem3 _ (by norm_num)⟩

theorem uniq_coord {p r z t : ℝ} {c k : ℤ} (hp : 0 ≤ p) (hr : 2*r < p)
    (a : |z + c*p - t| ≤ r) (b : |z + k*p - t| ≤ r) : c = k := by
  rw [abs_le] at a b
  rcases lt_trichotomy c k with l|l|l
  · have w : (c:ℝ)+1 ≤ k := by exact_mod_cast (show c+1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right w hp]
  · exact l
  have w : (k:ℝ)+1 ≤ c := by exact_mod_cast (show k+1 ≤ c by omega)
  linarith [mul_le_mul_of_nonneg_right w hp]

theorem small_of (l : Q.set ⊆ Q3 x u) (a : 2*(8+u) < d) (b : 2*(8+u) < J) :
    Small d J Q := by
  rintro v c k ⟨z,p,h⟩ ⟨z',p',h'⟩
  have t := spot_add h (l p) le_rfl
  have r := spot_add h' (l p') le_rfl
  simp only [Q3,FHG.pt,Set.mem_setOf_eq,image_site,image_time,space,clock,Prod.fst_add,Prod.snd_add,
    Int.cast_add,Int.cast_mul,Int.cast_natCast] at t r
  exact Prod.ext (uniq_coord (by positivity) a t.1 r.1)
    (Prod.ext (uniq_coord (by positivity) a t.2.1 r.2.1) (uniq_coord (by positivity) b t.2.2 r.2.2))

theorem small_fit (f : Fit x u Q) (a : 4*u ≤ d) (b : d ≤ J) : Small d J Q :=
  small_of f.close (by linarith [f.low]) (by linarith [f.low,show (d:ℝ) ≤ J by exact_mod_cast b])

def hit (d J : ℕ) (Q : Box) (v : FHG.Node) := ∃ c, (image d J c v).In Q

namespace Fold
variable (A : Fold d J G) (W : Window G)

def endAt (e : Fin G.E) (c : Copy) (b : Bool) :=
  image d J (c + A.wind e b) (tip G e b)

theorem tip_eq (i : Fin W.size) (b : Bool) :
    tip (A.plan W).graph i b = A.endAt (W.src i).2 (W.src i).1 b :=
  (A.plan W).at_tip i b

theorem translated_end (e : Fin G.E) (c : Copy) (b : Bool) :
    let v := A.endAt e c b
    v.site = (orig G e b).1 + space d c ∧
      |v.time - ((orig G e b).2 + clock J c)| ≤ 1 + η/2 := by
  obtain ⟨s,t,_⟩ := A.ends e b
  dsimp only [endAt]
  rw [image_add,image_site,image_time,s,add_sub_add_right_eq_sub]
  exact ⟨rfl,t⟩

theorem mates (e : Fin G.E) (c : Copy) :
    FHG.pt (A.endAt e c false) ∈ Q3 (FHG.pt (A.endAt e c true)) 8 := by
  obtain ⟨x,y,t⟩ := FHG.Anchor.step_size (A.kind e)
  obtain ⟨s,h⟩ := A.translated_end e c false
  obtain ⟨s',h'⟩ := A.translated_end e c true
  simp only [Q3,Set.mem_setOf_eq,FHG.pt,s,s',Prod.fst_add,Prod.snd_add,Int.cast_add,orig,
    Bool.false_eq_true,if_false,if_true,add_sub_add_right_eq_sub] at *
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show |(G.edge e).tl₀.1.1 - (G.edge e).hd₀.1.1| ≤ 8 by omega)
  · exact_mod_cast (show |(G.edge e).tl₀.1.2 - (G.edge e).hd₀.1.2| ≤ 8 by omega)
  · unfold η at *
    rw [abs_le] at h h' t ⊢
    constructor <;> linarith

def touches (e : Fin G.E) (c : Copy) (Q : Box) := ∃ b, (A.endAt e c b).In Q

theorem close {e : Fin G.E} {c : Copy} (v : A.touches e c Q) (b : Bool) :
    Near Q (A.endAt e c b) := by
  obtain ⟨i,p⟩ := v
  refine ⟨_,inside_set p.1 p.2.1.le p.2.2.le,?_⟩
  change _ ∈ Q3 (FHG.pt (A.endAt e c i)) _
  cases b <;> cases i
  · exact center_mem3 _ (by norm_num)
  · exact A.mates e c
  · exact spot_swap (A.mates e c)
  · exact center_mem3 _ (by norm_num)

theorem unique (s : Small d J Q) {e : Fin G.E} {c k : Copy}
    (v : A.touches e c Q) (w : A.touches e k Q) : c = k :=
  add_right_cancel (s _ _ _ (A.close v false) (A.close w false))

theorem hit_iff (s : Small d J Q) {e : Fin G.E} {c : Copy}
    (v : A.touches e c Q) (b : Bool) :
    hit d J Q (tip G e b) ↔ (A.endAt e c b).In Q := by
  refine ⟨?_,fun t => ⟨_,t⟩⟩
  rintro ⟨k,t⟩
  rw [s _ _ _ (near_self t) (A.close v b)] at t
  exact t

#print axioms small_fit
#print axioms mates
#print axioms unique
#print axioms hit_iff
end Fold
end P84T
