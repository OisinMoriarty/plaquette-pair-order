/-
Division of the old flags at a cut of side u, from their disjoint reserved
balls on the torus: nested in one period image of the cut, outside of all
images, or dropped, with a total premium of at most `shield K * u^2`.
-/
import FH.P84T_Relabel
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.RiskH.Translate hiding sites
open FH.P84A (Offset shiftT spaceT clockT ReadsOutside)
open FH.T (tF)
open FH.RiskF (spot_add spot_mono spot_swap center_mem3 fits limits near_slab shield)

variable {d J : ℕ} {Q R : Box} {F : FHG.Flag} {Fl : List FHG.Flag} {x : V3} {u K : ℝ} {o : Offset}

theorem housed_x (o : Offset) (F : FHG.Flag) :
    (housedFlag (o,F) d J).x = FH.P84R.move d J o F.x := by
  ext <;> simp [housedFlag,relocate,RiskH.Translate.point,FH.P84R.move,P84A.spaceT,P84A.clockT]

/-- the cut touches the eight-fold ball of the image `o` of the flag -/
def Hits (d J : ℕ) (Q : Box) (F : FHG.Flag) (o : Offset) : Prop :=
  ∃ z ∈ Q.set, z ∈ FH.Q3 (FH.P84R.move d J o F.x) (8*F.r)

def Meets (d J : ℕ) (Q : Box) (F : FHG.Flag) : Prop := ∃ o, Hits d J Q F o
def spot (d J : ℕ) (Q : Box) (F : FHG.Flag) : Offset :=
  if h : Meets d J Q F then h.choose else 0
theorem spot_hits (h : Meets d J Q F) : Hits d J Q F (spot d J Q F) := by
  rw [spot,dif_pos h]; exact h.choose_spec

def Deep (d J : ℕ) (Q : Box) (K u : ℝ) (p : Offset × FHG.Flag) : Prop :=
  p.2.r ≤ u/K ∧ Q.deep (FH.P84R.move d J p.1 p.2.x) (16*p.2.r)

def far (d J : ℕ) (Q : Box) (Fl : List FHG.Flag) := Fl.filter fun F => !decide (Meets d J Q F)
def close (d J : ℕ) (Q : Box) (Fl : List FHG.Flag) : List (Offset × FHG.Flag) :=
  (Fl.filter fun F => Meets d J Q F).map fun F => (spot d J Q F,F)
def nested (d J : ℕ) (Q : Box) (K u : ℝ) (Fl : List FHG.Flag) :=
  (close d J Q Fl).filter fun p => Deep d J Q K u p
def dropped (d J : ℕ) (Q : Box) (K u : ℝ) (Fl : List FHG.Flag) :=
  (close d J Q Fl).filter fun p => !decide (Deep d J Q K u p)

theorem close_mem {p : Offset × FHG.Flag} (h : p ∈ close d J Q Fl) :
    p.2 ∈ Fl ∧ Hits d J Q p.2 p.1 := by
  obtain ⟨F,m,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_of_mem_filter m,spot_hits (of_decide_eq_true (List.mem_filter.mp m).2)⟩

theorem divide_perm :
    (far d J Q Fl ++ (close d J Q Fl).map Prod.snd).Perm Fl := by
  rw [close,List.map_map,show (Prod.snd ∘ fun F => (spot d J Q F,F)) = id from rfl,List.map_id]
  exact List.perm_append_comm.trans (List.filter_append_perm _ _)

theorem split_perm :
    (nested d J Q K u Fl ++ dropped d J Q K u Fl).Perm (close d J Q Fl) :=
  List.filter_append_perm _ _

theorem prod_le_one (f : FHG.Flag → ℝ≥0∞) (h : ∀ F, f F ≤ 1) (l : List (Offset × FHG.Flag)) :
    (l.map fun p => f p.2).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (mul_le_mul' (h _) ih).trans_eq (one_mul _)

theorem divide_prod (f : FHG.Flag → ℝ≥0∞) (h : ∀ F, f F ≤ 1) :
    (Fl.map f).prod ≤ ((far d J Q Fl).map f).prod *
      ((nested d J Q K u Fl).map fun p => f p.2).prod := by
  rw [← ((divide_perm (d:=d) (J:=J) (Q:=Q)).map f).prod_eq,List.map_append,List.prod_append,List.map_map]
  refine mul_le_mul_left' ?_ _
  rw [← ((split_perm (K:=K) (u:=u)).map (f ∘ Prod.snd)).prod_eq,List.map_append,List.prod_append]
  exact mul_le_of_le_one_right' (prod_le_one f h _)

/-- the plain premium of a list, with unit coefficients -/
def load (Fl : List FHG.Flag) : ℝ := (Fl.map fun F => F.r ^ (3/2:ℝ)).sum

theorem divide_load : load Fl = load (far d J Q Fl) +
    load ((nested d J Q K u Fl).map Prod.snd) + load ((dropped d J Q K u Fl).map Prod.snd) := by
  unfold load
  rw [← ((divide_perm (d:=d) (J:=J) (Q:=Q)).map _).sum_eq,List.map_append,List.sum_append,
    ← (((split_perm (K:=K) (u:=u)).map Prod.snd).map _).sum_eq,List.map_append,List.map_append,
    List.sum_append,add_assoc]

/-- a flag that does not meet the cut has all its trials outside -/
theorem far_clear (p : P84A.Place d J Q) (s : Sized d J F) (h : ¬Meets d J Q F) :
    Clearly d J Q F := by
  have away (R : Box) (r : Reads F R) (z : V3) (hz : z ∈ R.set) (o : Offset) (w : V3)
      (hw : w ∈ Q.set) (n : w ∈ FH.Q3 (FH.P84R.move d J o z) 8) : False := by
    refine h ⟨o,w,hw,?_⟩
    have c := (FH.P84R.move_box d J o).mpr (r.close s.lo hz)
    exact spot_add n c (by linarith [s.lo])
  refine ⟨s,fun R r => r.inner s.lo s.dom s.hi s.per,fun R r x hx t t0 t1 => ?_,fun R r => ?_⟩
  · refine P84A.remote_of_shifts p fun a b k i => ?_
    refine away R r _ (RiskF.inside_set hx t0 t1) (a,b,k) _
      (RiskF.inside_set i.1 i.2.1.le i.2.2.le) ?_
    have e : ((((x.1+a*d : ℤ):ℝ),((x.2+b*d : ℤ):ℝ),t+k*J) : V3) =
        FH.P84R.move d J (a,b,k) ((x.1:ℝ),(x.2:ℝ),t) := by
      simp [FH.P84R.move]
    exact e ▸ center_mem3 (a:=8) _ (by norm_num)
  · rintro n ⟨c,i⟩ ⟨z,m,t⟩
    refine away R r z m c _ (RiskF.inside_set i.1 i.2.1.le i.2.2.le) ?_
    have e : FHG.pt (image d J c n) = FH.P84R.move d J c (FHG.pt n) := by
      simp [FH.P84R.move,FHG.pt,image_site,image_time,space,clock]
    change FHG.pt (image d J c n) ∈ _
    rw [e,FH.P84R.move_box]
    exact t

/-- a deep image has all its trials nested in the cut -/
theorem deep_nested (s : Sized d J F) (h : Q.deep (FH.P84R.move d J o F.x) (16*F.r)) :
    Nested d J Q o F := by
  refine ⟨s,fun R r => r.inner s.lo s.dom s.hi s.per,fun R r => ?_⟩
  have m : Reads (housedFlag (o,F) d J) (shiftT d J o R) := by
    obtain ⟨ph,v,w,a,b,rfl⟩ := r
    exact ⟨phase (spaceT d o) ph,v,w,a,b,(placement _ _ _ _ _ _).symm⟩
  obtain ⟨ph,v,w,a,b,e⟩ := m
  rw [e]
  have f := fits ph (housedFlag (o,F) d J).x (s.lo.trans a.1) b
  refine (f.margin (d:=16*F.r) (by rw [housed_x]; exact h) ?_).nest
  have : v ≤ 2*F.r := a.2
  linarith [s.lo]

theorem image_disjoint {F' : FHG.Flag} {o' : Offset}
    (h : ∀ c, Disjoint (FHG.Q3 F.x (16*F.r)) (FHG.shV d J c (FHG.Q3 F'.x (16*F'.r)))) :
    Disjoint (FH.Q3 (FH.P84R.move d J o F.x) (16*F.r))
      (FH.Q3 (FH.P84R.move d J o' F'.x) (16*F'.r)) := by
  refine Set.disjoint_left.mpr fun p a b => ?_
  have r : p = FH.P84R.move d J o (FH.P84R.move d J (-o) p) := by
    rw [FH.P84R.move_add,add_neg_cancel,FH.P84R.move_zero]
  rw [r,FH.P84R.move_box] at a
  have b' := (FH.P84R.move_box d J (-o)).mpr b
  rw [FH.P84R.move_add] at b'
  refine Set.disjoint_left.mp (h (-o+o')) a ?_
  rw [FH.P84R.shifted_box]
  exact b'

/-- a flag that meets the cut is not larger than the cut: its reserved ball
does not contain the centre -/
theorem close_small (f : RiskF.Fit x u Q) (a : ¬FH.P84R.Near d J x F.x (16*F.r))
    (h : Hits d J Q F o) : F.r ≤ u := by
  by_contra q
  obtain ⟨z,i,j⟩ := h
  have t := spot_swap (f.close i)
  have := f.low
  exact a ⟨o,spot_mono (by linarith [not_le.mp q]) (spot_add t j le_rfl)⟩

/-- all dropped flags together cost at most the area of the cut -/
theorem dropped_load {r₀ rm : ℝ} {P : Params} (hK : (1:ℝ) ≤ P.K) (f : RiskF.Fit x u Q)
    (ok : FHG.FlagsOkT r₀ rm d J Fl) (lo : 1 ≤ r₀)
    (a : ∀ F ∈ Fl, ¬FH.P84R.Near d J x F.x (16*F.r)) :
    load ((dropped d J Q P.K u Fl).map Prod.snd) ≤ shield P*u^2 := by
  have hu := f.low
  have U : 0 ≤ u := by linarith
  have K0 : (0:ℝ) < P.K := by linarith
  let one (p : Offset × FHG.Flag) : FH.Flag :=
    ⟨FH.P84R.move d J p.1 p.2.x,p.2.r,1,.half,false,p.2.law⟩
  let L := (dropped d J Q P.K u Fl).map one
  let A := 4*1228800*(P.K:ℝ)*u^2
  have get {F : FH.Flag} (m : F ∈ L) : ∃ p : Offset × FHG.Flag, p.2 ∈ Fl ∧ Hits d J Q p.2 p.1 ∧
      ¬Deep d J Q P.K u p ∧ one p = F := by
    obtain ⟨p,m,e⟩ := List.mem_map.mp m
    have k := List.mem_filter.mp m
    exact ⟨p,(close_mem k.1).1,(close_mem k.1).2,by simpa using k.2,e⟩
  have p : Packed L A := by
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.sublist List.filter_sublist ?_
      rw [close,List.pairwise_map]
      exact (ok.disj.sublist List.filter_sublist).imp fun h => image_disjoint h
    · intro F m
      obtain ⟨p,_,_,_,rfl⟩ := get m
      change (1:ℝ) ≤ 2
      norm_num
    intro T ht
    have y := zero_le_one.trans ht
    refine ⟨⋃ j, slab Q (2*u) (P.K*T) j,
      (vol_slabs Q (by positivity) (by positivity)).trans_eq ?_,?_⟩
    · unfold A
      congr 1
      ring
    intro F m n
    obtain ⟨p,i,⟨z,j,g⟩,t,rfl⟩ := get m
    change p.2.r ≤ 2*T at n
    have s := close_small f (a _ i) ⟨z,j,g⟩
    have w : 2*T ≤ 2*(P.K*T) := by nlinarith
    refine near_slab (F:=one p) (limits f.cube f.side hu) (lo.trans (ok.scale _ i).1) s
      (n.trans w) j g ?_
    by_cases v : p.2.r ≤ u/P.K
    · exact Or.inr fun b => t ⟨v,b⟩
    left
    have b := (div_lt_iff₀ K0).1 (lt_of_not_ge v)
    linarith only [b,mul_le_mul_of_nonneg_right n K0.le]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt u (show (1:ℝ) < 4 by norm_num)
  have d₀ := p.bound (by unfold A; positivity) j le_rfl
    (fun F m => by
      obtain ⟨p,i,_,_,rfl⟩ := get m
      simpa using lo.trans (ok.scale _ i).1)
    (fun F m => by
      obtain ⟨p,i,h,_,rfl⟩ := get m
      simpa using (close_small f (a _ i) h).trans hj.le)
  have e : premium L = load ((dropped d J Q P.K u Fl).map Prod.snd) := by
    unfold premium load L
    rw [List.map_map,List.map_map]
    congr 2
    funext p
    exact one_mul _
  rw [← e]
  refine d₀.trans_eq ?_
  unfold A shield
  ring

/-- the relocated nested flags are a legal family of the cut -/
theorem nested_ok {r₀ rm : ℝ} {P : Params} (ok : FHG.FlagsOkT r₀ rm d J Fl)
    (one : ∀ F ∈ Fl, F.rho = 1) (hu : 0 ≤ u) :
    FHG.FlagsOk P r₀ u Q (localFlags d J (nested d J Q P.K u Fl)) := by
  have get {F : FHG.Flag} (m : F ∈ localFlags d J (nested d J Q P.K u Fl)) :
      ∃ p : Offset × FHG.Flag, p.2 ∈ Fl ∧ Deep d J Q P.K u p ∧ housedFlag p d J = F := by
    obtain ⟨p,m,e⟩ := List.mem_map.mp m
    have k := List.mem_filter.mp m
    exact ⟨p,(close_mem k.1).1,by simpa using k.2,e⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    exact ⟨(ok.scale _ i).1,g.1⟩
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    rw [housed_x]
    exact g.2
  · unfold localFlags nested close
    rw [List.pairwise_map]
    refine List.Pairwise.sublist List.filter_sublist ?_
    rw [List.pairwise_map]
    refine (ok.disj.sublist List.filter_sublist).imp fun h => ?_
    rw [housed_x,housed_x]
    exact image_disjoint h
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    change 0 ≤ p.2.rho ∧ p.2.rho ≤ _
    rw [one _ i]
    exact ⟨zero_le_one,by linarith [Real.rpow_nonneg hu (-P.δ)]⟩
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    exact (law _ _ _).trans (ok.law _ i)

/-- the division, complete -/
theorem share_flags {r₀ rm : ℝ} (p : P84A.Place d J Q) (ok : FHG.FlagsOkT r₀ rm d J Fl)
    (lo : 1024 ≤ r₀) (hi : 8*rm ≤ d) (per : d ≤ J) :
    Share d J Q Fl (nested d J Q K u Fl) (far d J Q Fl) := by
  have size (F) (m : F ∈ Fl) : Sized d J F :=
    ⟨ok.dom F m,lo.trans (ok.scale F m).1,by linarith [(ok.scale F m).2],per⟩
  refine ⟨fun F m => ?_,fun a m => ?_,fun f h => divide_prod f h⟩
  · have k := List.mem_filter.mp m
    exact far_clear p (size F k.1) (by simpa using k.2)
  · have k := List.mem_filter.mp m
    exact deep_nested (size _ (close_mem k.1).1) (of_decide_eq_true k.2).2

#print axioms dropped_load
#print axioms nested_ok
#print axioms share_flags
#print axioms divide_prod
#print axioms divide_load
#print axioms far_clear
#print axioms deep_nested
end P84T
