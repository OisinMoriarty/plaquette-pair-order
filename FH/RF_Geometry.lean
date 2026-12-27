import FH.RF_Prior
import FH.R6_Geo

/-
Closed boxes, reserves and margin calculus for all phases.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
theorem center_mem3 (x : V3) (h : 0 ≤ a) : x ∈ Q3 x a := by simp [Q3,h]
theorem spot_mono (l : u ≤ s) : Q3 x u ⊆ Q3 x s :=
  fun _ h => ⟨h.1.trans l,h.2.1.trans l,h.2.2.trans l⟩
theorem spot_swap (h : x ∈ Q3 y a) : y ∈ Q3 x a := by
  simp only [Q3,Set.mem_setOf_eq,abs_le] at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
theorem spot_add (j : x ∈ Q3 y a) (k : y ∈ Q3 z u) (h : a+u ≤ s) : x ∈ Q3 z s := by
  simp only [Q3,Set.mem_setOf_eq,abs_le] at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem inside_set {i : Site} (h : i ∈ Q.sites) (h₁ : Q.t0 ≤ t) (h₂ : t ≤ Q.t1) :
    ((i.1:ℝ),(i.2:ℝ),t) ∈ Q.set := by
  rw [mem_s] at h
  have a : (Q.x1:ℝ) ≤ i.1 := by exact_mod_cast h.1.1
  have b : (i.1:ℝ)+1 ≤ Q.x1 + Q.L1 := by
    exact_mod_cast (show i.1+1 ≤ Q.x1+Q.L1 by omega)
  have c : (Q.x2:ℝ) ≤ i.2 := by exact_mod_cast (show Q.x2 ≤ i.2 by omega)
  have d : (i.2:ℝ)+1 ≤ Q.x2 + Q.L2 := by
    exact_mod_cast (show i.2+1 ≤ Q.x2+Q.L2 by omega)
  exact ⟨by dsimp;linarith,by dsimp;linarith,by dsimp;linarith,by dsimp;linarith,h₁,h₂⟩

theorem margin_iff (hw : 0 ≤ w) :
    Inset Q V w ↔ ∀ y ∈ V.set, Q.deep y w := by
  constructor
  · rintro ⟨a,b,d,e,f,g⟩ y ⟨A,B,C,D,E,F⟩ z hz
    simp only [Q3,Set.mem_setOf_eq,abs_le] at hz
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  intro H
  have l : (x0 V,y0 V,V.t0) ∈ V.set :=
    ⟨le_rfl,by simp [x0],le_rfl,by simp [y0],le_rfl,by simp [Box.t1,V.hlen.le]⟩
  have m : (x1 V,y1 V,V.t1) ∈ V.set :=
    ⟨by simp [x1],le_rfl,by simp [y1],le_rfl,by simp [Box.t1,V.hlen.le],le_rfl⟩
  have A := H _ l (show (x0 V-w,y0 V-w,V.t0-w) ∈ Q3 (x0 V,y0 V,V.t0) w by simp [Q3,abs_of_nonneg hw])
  have B := H _ m (show (x1 V+w,y1 V+w,V.t1+w) ∈ Q3 (x1 V,y1 V,V.t1) w by simp [Q3,abs_of_nonneg hw])
  simp only [Box.set,Set.mem_setOf_eq,x0,x1,y0,y1] at A B
  constructor <;> linarith

theorem Inset.trans (h : Inset Q V d) (i : Inset V R w) (m : t ≤ d+w) : Inset Q R t := by
  obtain ⟨a,b,d,e,f,g⟩ := h
  obtain ⟨A,B,C,D,E,F⟩ := i
  constructor <;> linarith

theorem Inset.nest (h : Inset Q V 9) : Nest Q V := by
  obtain ⟨a,b,d,e,f,g⟩ := h
  exact ⟨by exact_mod_cast (show (Q.x1:ℝ)+1 ≤ V.x1 by linarith),
    by exact_mod_cast (show (V.x1:ℝ)+V.L1+1 ≤ Q.x1+Q.L1 by linarith),
    by exact_mod_cast (show (Q.x2:ℝ)+1 ≤ V.x2 by linarith),
    by exact_mod_cast (show (V.x2:ℝ)+V.L2+1 ≤ Q.x2+Q.L2 by linarith),
    by linarith,by linarith⟩

theorem Inset.sub (h : Inset Q V 9) :
    V.sites ⊆ Q.sites ∧ Q.t0 ≤ V.t0 ∧ V.t1 ≤ Q.t1 :=
  ⟨fun _ i => (h.nest.hold i).1,h.nest.t0.le,h.nest.t1.le⟩
#print axioms margin_iff
#print axioms Inset.sub
end FH.RiskF
end

/-
Every trial fits in twice its scale and contains the giving point with one twentieth of the side to spare.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
structure Fit (x : V3) (u : ℝ) (V : Box) : Prop where
  low : 1024 ≤ u
  cube : V.IsCube
  side : V.s = u
  visit : Visit V
  close : V.set ⊆ Q3 x u
  deep : V.deep x (u/20)

private theorem axis {a x : ℝ} {n : ℕ} (hu : 1024 ≤ u)
    (l : |(n:ℝ)-u| ≤ 128) (w : |a+((n:ℝ)-1)/2-x| ≤ u/8+257) :
    (x-u ≤ a-1/2 ∧ a+(n:ℝ)-1/2 ≤ x+u) ∧
    (a-1/2 ≤ x-u/20 ∧ x+u/20 ≤ a+(n:ℝ)-1/2) := by
  rw [abs_le] at w l
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem fit_of (q : FH.R6.Tb x u V) (hu : 1024 ≤ u) (h : V.s = u)
    (v : Visit V) : Fit x u V := by
  subst u
  have hl : |(V.L2:ℝ)-V.s| ≤ 128 := q.L.1 ▸ q.L.2
  obtain ⟨⟨a,b⟩,c,d⟩ := axis hu q.L.2 q.x1
  obtain ⟨⟨f,g⟩,i,j⟩ := axis hu hl q.x2
  have t := abs_le.mp q.t
  have l := q.len
  refine ⟨hu,⟨q.lat,q.L.1,by norm_num [b₀];exact q.L.2,q.len⟩,rfl,v,?_,?_⟩
  · rintro y ⟨A,B,C,D,E,F⟩
    simp only [Q3,Set.mem_setOf_eq,abs_le]
    unfold Box.t1 at F
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  intro y hy
  simp only [Q3,Set.mem_setOf_eq,abs_le] at hy
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by unfold Box.t1; linarith⟩

theorem fits (ph : Phase) (x : V3) (hu : 1024 ≤ u) (h : v ∈ cubeS (1/8) u) :
    Fit x u (cand ph x u v) :=
  fit_of (FH.R6.tb_cand ph x (by linarith : 0 < u) le_rfl (by linarith) h)
    hu rfl ⟨ph,x,u,v,rfl⟩

theorem Fit.margin (j : Fit x u V) (h : Q.deep x d) (i : u+9 ≤ d) : Inset Q V 9 := by
  refine (margin_iff (by norm_num : (0:ℝ) ≤ 9)).2 ?_
  intro y hy z hz
  exact h (spot_add hz (j.close hy) (by linarith))

theorem Trial.fit (a : Trial F R) (h : 1024 ≤ F.r) :
    ∃ u ∈ Set.Icc F.r (2*F.r), Fit F.x u R := by
  obtain ⟨ph,u,v,hu,hv,rfl⟩ := a
  exact ⟨u,hu,fits ph F.x (h.trans hu.1) hv⟩

theorem housed (h : 1024 ≤ F.r) (i : V.deep F.x d) (l : 2*F.r+9 ≤ d) :
    Interior V F := by
  refine ⟨by linarith,?_⟩
  intro R k
  obtain ⟨u,hu,z⟩ := k.fit h
  exact (z.margin i (by linarith [hu.2])).nest

#print axioms fits
#print axioms housed
end FH.RiskF
end

/-
Tests on an enclosing or remote trial box are preserved by surgery.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
open FH.HX.Sh
def markAt (i : Node) : V3 := ((i.site.1:ℝ), (i.site.2:ℝ), i.time)
theorem point_in {i : Node} (h : Here V i) : markAt i ∈ V.set :=
  inside_set h.1 h.2.1 h.2.2
theorem Close.point {i j : Node} (h : Close i j) : markAt i ∈ Q3 (markAt j) 8 := by
  have a : |(i.site.1:ℝ)-j.site.1| ≤ 1 := by exact_mod_cast h.x
  have b : |(i.site.2:ℝ)-j.site.2| ≤ 1 := by exact_mod_cast h.y
  exact ⟨a.trans (by norm_num),b.trans (by norm_num),h.t⟩
theorem loc {i : Node} (h : i.In V) : Here V i := ⟨h.1,h.2.1.le,h.2.2.le⟩

theorem Inset.watch (h : Inset R V 9) : Watch V R := by
  have a := h.nest
  refine ⟨fun i j p q => iff_of_true (h.neighbor (loc p) q)
    ⟨(a.hold p.1).1,a.t0.trans p.2.1,p.2.2.trans a.t1⟩,?_,
    fun _ _ w => (lt_asymm a.t0 w.2.1),fun _ _ w => (lt_asymm a.t1 w.2.2)⟩
  intro t e p k
  obtain ⟨_,x,o,a,b,c₁,c₂,rfl,n⟩ := k.cross
  exact n (iff_of_true (h.sub.1 (p.1 ⟨x,a,c₁⟩ (by simp [FreeEvent.units])))
    (h.sub.1 (p.1 ⟨nbr x o,b,c₂⟩ (by simp [FreeEvent.units]))))

theorem remote_watch (h : ∀ x ∈ V.set, ∀ y ∈ R.set, x ∉ Q3 y 8) : Watch V R := by
  have no : ∀ x ∈ V.set, x ∉ R.set :=
    fun x p q => h x p x q (center_mem3 x (by norm_num))
  refine ⟨?_,?_,?_,?_⟩
  · intro i j p q
    exact iff_of_false (fun a => h _ (point_in (loc p)) _ (point_in (loc a)) q.symm.point)
      (fun a => no _ (point_in (loc p)) (point_in (loc a)))
  · intro t e p k
    obtain ⟨⟨l,u⟩,x,o,a,b,c₁,c₂,rfl,n⟩ := k.cross
    have m := fun (y : Site) (hy : y ∈ V.sites) => no _ (inside_set hy p.2.1.le p.2.2.le)
    exact n (iff_of_false
      (fun q => m x (p.1 ⟨x,a,c₁⟩ (by simp [FreeEvent.units])) (inside_set q l.le u.le))
      (fun q => m (nbr x o) (p.1 ⟨nbr x o,b,c₂⟩ (by simp [FreeEvent.units])) (inside_set q l.le u.le)))
  · intro i m p
    exact no _ (inside_set p.1 p.2.1.le p.2.2.le)
      (inside_set m le_rfl (by unfold Box.t1;linarith [R.hlen]))
  intro i m p
  exact no _ (inside_set p.1 p.2.1.le p.2.2.le)
    (inside_set m (by unfold Box.t1;linarith [R.hlen]) le_rfl)

def Near (V : Box) (F : Flag) := ∃ z ∈ V.set, z ∈ Q3 F.x (8*F.r)
theorem exterior (h : 1024 ≤ F.r) (j : ¬Near V F) : Exterior V F := by
  refine ⟨by linarith,?_⟩
  intro R k
  obtain ⟨u,hu,a⟩ := k.fit h
  exact remote_watch fun x hx y hy d => j ⟨x,hx,
    spot_add d (a.close hy) (by linarith [hu.2])⟩

#print axioms exterior
#print axioms Inset.watch
end FH.RiskF
end

/-
The discarded reserves that can see a recut fit in six boundary slabs, including the flags too large to be retained inside.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
section
variable {F : Flag} {R : ℝ}
private theorem side {a b z x y r : ℝ} (hz : a ≤ z) (hz' : z ≤ b) (hb : b-a ≤ 2*u)
    (hx : |z-x| ≤ 8*r) (hy : |y-x| ≤ 16*r) (hr : 1 ≤ r) (hru : r ≤ u) :
    y ∈ spanI a (20*(2*u)) := by
  rw [abs_le] at hx hy
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  exact ⟨by linarith,by linarith⟩

private theorem around {a b z x y w r : ℝ} (hz : a ≤ z) (hz' : z ≤ b)
    (hx : |z-x| ≤ 8*r) (hy : |y-x| ≤ 16*r) (hw : |w-x| ≤ 16*r) (hr : 1 ≤ r) (hru : r ≤ 2*R) :
    (w < a → y ∈ spanI a (64*R)) ∧ (b < w → y ∈ spanI b (64*R)) := by
  rw [abs_le] at hx hy hw
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem near_slab (hb : Limits Q u) (hr : 1 ≤ F.r) (hru : F.r ≤ u) (hrR : F.r ≤ 2*R)
    {z : V3} (hz : z ∈ Q.set) (hz' : z ∈ Q3 F.x (8*F.r))
    (hn : u ≤ 2*R ∨ ¬Q.deep F.x (16*F.r)) :
    Q3 F.x (16*F.r) ⊆ ⋃ f, slab Q (2*u) R f := by
  intro y hy
  obtain ⟨a,b,d₁,d₂,t,t'⟩ := hz
  have i : x1 Q - x0 Q ≤ 2*u := by unfold x1 x0;linarith [hb.1]
  have j : y1 Q - y0 Q ≤ 2*u := by unfold y1 y0;linarith [hb.2.1]
  have k : Q.t1 - Q.t0 ≤ 2*u := by unfold Box.t1;linarith [hb.2.2]
  have sx := side a b i hz'.1 hy.1 hr hru
  have sy := side d₁ d₂ j hz'.2.1 hy.2.1 hr hru
  have st := side t t' k hz'.2.2 hy.2.2 hr hru
  rcases hn with l|hn
  · refine Set.mem_iUnion.mpr ⟨.x1lo,?_,sy,st⟩
    have h₁ := abs_le.1 (show |z.1-F.x.1| ≤ 8*F.r from hz'.1)
    have h₂ := abs_le.1 hy.1
    change x0 Q ≤ z.1 at a
    change z.1 ≤ x1 Q at b
    change |y.1-x0 Q| ≤ 64*R
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp hn
  have ex := around a b hz'.1 hy.1 hw.1 hr hrR
  have ey := around d₁ d₂ hz'.2.1 hy.2.1 hw.2.1 hr hrR
  have et := around t t' hz'.2.2 hy.2.2 hw.2.2 hr hrR
  by_cases h1 : w.1 < x0 Q
  · exact Set.mem_iUnion.mpr ⟨.x1lo,ex.1 h1,sy,st⟩
  by_cases h2 : x1 Q < w.1
  · exact Set.mem_iUnion.mpr ⟨.x1hi,ex.2 h2,sy,st⟩
  by_cases h3 : w.2.1 < y0 Q
  · exact Set.mem_iUnion.mpr ⟨.x2lo,sx,ey.1 h3,st⟩
  by_cases h4 : y1 Q < w.2.1
  · exact Set.mem_iUnion.mpr ⟨.x2hi,sx,ey.2 h4,st⟩
  by_cases h5 : w.2.2 < Q.t0
  · exact Set.mem_iUnion.mpr ⟨.tlo,sx,sy,et.1 h5⟩
  by_cases h6 : Q.t1 < w.2.2
  · exact Set.mem_iUnion.mpr ⟨.thi,sx,sy,et.2 h6⟩
  exact (hn ⟨le_of_not_gt h1,le_of_not_gt h2,le_of_not_gt h3,le_of_not_gt h4,
    le_of_not_gt h5,le_of_not_gt h6⟩).elim


end

#print axioms near_slab
end FH.RiskF
end

/-
The total discarded reward is bounded by a constant depending on K times the cut area, uniformly in the parent side.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
theorem subflags (h : FlagsOk P r₀ s Q Fl) (l : Fa.Sublist Fl) :
    FlagsOk P r₀ s Q Fa :=
  ⟨fun F m => h.scale F (l.subset m),fun F m => h.inside F (l.subset m),
   h.disj.sublist l,fun F m => h.coef F (l.subset m),fun F m => h.law F (l.subset m)⟩

theorem limits (h : V.IsCube) (hs : V.s = u) (hu : 1024 ≤ u) : Limits V u := by
  obtain ⟨_,e,a,b⟩ := h
  rw [hs] at a b
  norm_num [b₀,abs_le] at a
  unfold Limits
  rw [← e,b]
  exact ⟨by linarith,by linarith,by linarith⟩

def shield (P : Params) : ℝ := 4 * (4*1228800*(P.K:ℝ))
theorem shield_nn (P : Params) : 0 ≤ shield P := by unfold shield; positivity
theorem shield_same (h : SameP X.X.P₀ c.P) : shield c.P = shield X.X.P₀ := by
  unfold shield;rw [h.2.2.2.2.2.2.2.2.2]

def Burn (P : Params) (V : Box) (u : ℝ) (F : Flag) := Near V F ∧ ¬keep P u V F
def hot (P : Params) (V : Box) (u : ℝ) (Fl : List Flag) := Fl.filter fun F => Burn P V u F

theorem burn_paid (h : FlagsOk c.P c.r₀ c.D Q Fl) (r : Reserve rk X Cs ps c b L)
    (z : V.IsCube) (hs : V.s = u) (hu : 1024 ≤ u)
    (k : ∀ F ∈ Fl, Near V F → F.r ≤ u) :
    premium (hot c.P V u Fl) ≤ shield X.X.P₀*u^2 := by
  have a : FlagsOk c.P c.r₀ c.D Q (hot c.P V u Fl) := subflags h List.filter_sublist
  have l : 1 ≤ c.r₀ := by linarith [r.cheap,r.prior.par.1]
  have k₀ : (1:ℝ) ≤ c.P.K := by linarith [r.K₀]
  have f : ∀ F ∈ hot c.P V u Fl, F.r ≤ u := by
    intro F m
    have w : Burn c.P V u F := of_decide_eq_true (List.mem_filter.1 m).2
    exact k F (List.mem_of_mem_filter m) w.1
  let A := 4*1228800*(c.P.K:ℝ)*u^2
  have p : Packed (hot c.P V u Fl) A := by
    refine ⟨a.disj,fun F m => by linarith [(a.coef F m).2,
      Real.rpow_le_one_of_one_le_of_nonpos r.D (neg_nonpos.mpr r.δ)],?_⟩
    intro T ht
    have y := zero_le_one.trans ht
    have U : 0 ≤ u := by linarith
    refine ⟨⋃ j, slab V (2*u) (c.P.K*T) j,
      (vol_slabs V (by positivity) (by positivity)).trans_eq ?_,?_⟩
    · unfold A
      congr 1
      ring
    intro F m n
    obtain ⟨⟨i,j,g⟩,t⟩ : Burn c.P V u F := of_decide_eq_true (List.mem_filter.1 m).2
    have w : 2*T ≤ 2*(c.P.K*T) := by nlinarith
    refine near_slab (limits z hs hu) (l.trans (a.scale F m).1) (f F m) (n.trans w) j g ?_
    by_cases v : F.r ≤ u/c.P.K
    · exact Or.inr fun b => t ⟨v,b⟩
    left
    have b := (div_lt_iff₀ (zero_lt_one.trans_le k₀)).1 (lt_of_not_ge v)
    linarith only [b,mul_le_mul_of_nonneg_right n (Nat.cast_nonneg c.P.K)]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt u (show (1:ℝ) < 4 by norm_num)
  have d := p.bound (by unfold A;positivity) j le_rfl
    (fun F m => by simpa using l.trans (a.scale F m).1)
    (fun F m => by simpa using (f F m).trans hj.le)
  rw [← shield_same r.same]
  refine d.trans_eq ?_
  unfold A shield
  ring

#print axioms burn_paid
end FH.RiskF
end

/-
Split remaining flags across a cut without double billing, preserving the rules of the original parent and the new side.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
def cool (P : Params) (V : Box) (u : ℝ) (Fl : List Flag) :=
  Fl.filter fun F => !decide (Burn P V u F)
def stays (V : Box) (Fl : List Flag) := Fl.filter fun F => !decide (Near V F)
def enters (V : Box) (Fl : List Flag) := Fl.filter fun F => Near V F
def Clean (P : Params) (V : Box) (u : ℝ) (Fl : List Flag) :=
  ∀ F ∈ Fl, Near V F → keep P u V F
theorem Clean.sub (x : Clean P V u Fl) (h : Fa.Sublist Fl) : Clean P V u Fa :=
  fun F m => x F (h.subset m)
theorem cool_clean (P : Params) (V : Box) (u : ℝ) (Fl : List Flag) :
    Clean P V u (cool P V u Fl) := by
  intro F h p
  have q := (List.mem_filter.1 h).2
  by_contra k
  have a : Burn P V u F := ⟨p,k⟩
  simp [a] at q
theorem stays_far (h : F ∈ stays V Fl) : ¬Near V F := by
  simpa using (List.mem_filter.1 h).2
theorem enters_kept (x : Clean P V u Fl) (h : F ∈ enters V Fl) : keep P u V F :=
  x F (List.mem_of_mem_filter h) (of_decide_eq_true (List.mem_filter.1 h).2)
theorem enter_ok (r : Reserve rk X Cs ps c b L) (h : FlagsOk c.P c.r₀ c.D Q Fl)
    (x : Clean c.P V u Fl) (z : 0 < u) (a : u ≤ c.D) :
    FlagsOk c.P c.r₀ u V (enters V Fl) := by
  have k : FlagsOk c.P c.r₀ c.D Q (enters V Fl) := subflags h List.filter_sublist
  exact ⟨fun F m => ⟨(k.scale F m).1,(enters_kept x m).1⟩,
    fun F m => (enters_kept x m).2,k.disj,fun F m => ⟨(k.coef F m).1,
      (k.coef F m).2.trans (add_le_add_left
        (Real.rpow_le_rpow_of_nonpos z a (neg_nonpos.mpr r.δ)) _)⟩,k.law⟩

def Omit (Fl Fa : List Flag) (t : ℝ) :=
  (∀ f : Flag → ℝ≥0∞, (∀ F,f F ≤ 1) → (Fl.map f).prod ≤ (Fa.map f).prod) ∧
  premium Fl ≤ t + premium Fa

theorem cool_omit (h : premium (hot P V u Fl) ≤ t) :
    Omit Fl (cool P V u Fl) t := by
  have w : (hot P V u Fl ++ cool P V u Fl).Perm Fl := List.filter_append_perm _ _
  constructor
  · intro f q
    rw [← (w.map f).prod_eq,List.map_append,List.prod_append]
    exact (mul_le_mul' (prod_le_one' _ fun F => q F) le_rfl).trans_eq (one_mul _)
  have j : premium Fl = premium (hot P V u Fl) + premium (cool P V u Fl) := by
    unfold premium
    rw [← (w.map _).sum_eq,List.map_append,List.sum_append]
  exact j.trans_le (add_le_add_right h _)

theorem clean_assign (r : Reserve rk X Cs ps c b L) (h : FlagsOk c.P c.r₀ c.D Q Fa)
    (x : Clean c.P V u Fa) (l : Omit Fl Fa t)
    (e₁ : ∀ F ∈ f, Interior V F) (e₂ : ∀ R ∈ o, Watch V R) :
    Allocate V Fl (enters V Fa) (stays V Fa) o f t := by
  have a : 1024 ≤ c.r₀ := by linarith [r.start,r.floor_le,r.cheap]
  have b : (enters V Fa ++ stays V Fa).Perm Fa := List.filter_append_perm _ _
  refine ⟨e₁,e₂,?_,?_,?_,?_⟩
  · intro F m
    have y := a.trans (h.scale F (List.mem_of_mem_filter m)).1
    exact housed y (enters_kept x m).2 (by linarith)
  · exact fun F m => exterior (a.trans (h.scale F (List.mem_of_mem_filter m)).1) (stays_far m)
  · intro f q
    refine (l.1 f q).trans_eq ?_
    rw [← (b.map f).prod_eq,List.map_append,List.prod_append,mul_comm]
  refine l.2.trans_eq ?_
  unfold premium
  rw [← (b.map _).sum_eq,List.map_append,List.sum_append]
  ring
#print axioms clean_assign
#print axioms cool_omit
#print axioms enter_ok
end FH.RiskF
end
