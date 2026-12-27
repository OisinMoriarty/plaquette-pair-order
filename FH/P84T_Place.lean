import FH.P84T_Shared
import FH.P84R_Distance
noncomputable section
namespace P84T
open FH Classical RiskF P84R
open FHG.Anchor (Copy Inner shift_int shift_tm)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}
  {x : V3} {u : ℝ}

theorem dom_node {v : FHG.Node} (h : Origin d J v) : Dom d J (FHG.pt v) := by
  have s := (R4.mem_bx _).mp h.1
  simp only [Dom,FHG.pt]
  exact ⟨by exact_mod_cast s.1.1,by exact_mod_cast s.1.2,
    by exact_mod_cast s.2.1,by exact_mod_cast s.2.2,h.2⟩

theorem place (m : Dom d J x) (f : Fit x u Q) (a : 4*u ≤ d) (b : d ≤ J) :
    P84A.Place d J Q := by
  obtain ⟨p,r,s,t,i,j⟩ := m
  have n : (d:ℝ) ≤ J := by exact_mod_cast b
  have z := f.low
  have k := f.cube
  have c := f.side
  have l := k.2.2.1
  norm_num [b₀,abs_le] at l
  have w : Q.L1 < d := by exact_mod_cast (show (Q.L1:ℝ) < d by linarith)
  have y : Q.len < J := by linarith [k.2.2.2]
  have e := f.deep (center_mem3 x (show 0 ≤ u/20 by linarith))
  have g : Q.t0 ≤ Q.t1 := e.2.2.2.2.1.trans e.2.2.2.2.2
  have h : -(J:ℝ) ≤ Q.t0 ∧ Q.t1 < 2*J := by
    have l := (f.close (show (x.1,x.2.1,Q.t0) ∈ Q.set from
      ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,le_rfl,g⟩)).2.2
    have v := (f.close (show (x.1,x.2.1,Q.t1) ∈ Q.set from
      ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,g,le_rfl⟩)).2.2
    change |Q.t0-x.2.2| ≤ u at l
    change |Q.t1-x.2.2| ≤ u at v
    constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp v).2]
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ d by linarith),by exact_mod_cast (show (0:ℝ) < J by linarith),
    w,k.2.1 ▸ w,y,?_,h.1,h.2⟩
  intro v hv
  have o := f.close (inside_set hv le_rfl g)
  change |(v.1:ℝ)-x.1| ≤ u ∧ |(v.2:ℝ)-x.2.1| ≤ u ∧ _ at o
  have q : -(d:ℝ) ≤ v.1 ∧ (v.1:ℝ) < 2*d ∧ -(d:ℝ) ≤ v.2 ∧ (v.2:ℝ) < 2*d := by
    obtain ⟨k,h⟩ := abs_le.mp o.1
    obtain ⟨w,y⟩ := abs_le.mp o.2.1
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact_mod_cast q

theorem inner (p : P84A.Place d J Q) : Inner d J Q := by
  intro v h
  obtain ⟨a,b,c,e⟩ := p.sites v.site h.1
  exact ⟨⟨a,b⟩,⟨c,e⟩,p.lo.trans h.2.1.le,h.2.2.trans p.hi⟩

theorem small_copy {v : FHG.Node} {c : Copy} (p : Origin d J v) (a : Inner d J Q)
    (h : (image d J c v).In Q) : c ∈ FHG.cps 1 := by
  have z := a _ h
  simp only [image_site,image_time,space,clock,Prod.fst_add,Prod.snd_add,Int.cast_mul,Int.cast_natCast] at z
  have t := (R4.mem_bx _).mp p.1
  rw [R4.mem_cps (by norm_num)]
  exact ⟨shift_int t.1 z.1,shift_int t.2 z.2.1,shift_tm p.2 z.2.2⟩

def Wide (A : Fold d J G) (W : Window G) :=
  ∀ (c : Copy), c ∈ FHG.cps 1 → ∀ e b, ∃ i, W.src i = (c - A.wind e b,e)

theorem Wide.cover (w : Wide A W) (a : Inner d J Q) : A.Covers W Q :=
  fun v h e b _ => w v.1 (small_copy (A.dom v.2) a h) e b

theorem Wide.cut (w : Wide A W) (m : Dom d J x) (f : Fit x u Q) (a : 4*u ≤ d) (b : d ≤ J) :
    Cut A W Q :=
  ⟨small_fit f a b,w.cover (inner (place m f a b))⟩

theorem wide_initial (g : FHGR.U.GraphOkT d J G) :
    Wide (initial (FHG.Anchor.ok g)) (shell (FHG.anchorG G)) :=
  fun _ h e b => found (FHG.anchorG G) _ (FHG.Anchor.difference h (initial_wind (FHG.Anchor.ok g)
    (FHG.Anchor.rooted G) e b)) _

#print axioms dom_node
#print axioms place
#print axioms inner
#print axioms small_copy
#print axioms Wide.cover
#print axioms Wide.cut
#print axioms wide_initial
end P84T
