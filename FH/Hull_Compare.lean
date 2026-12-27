/-
Hull: torus energy of a cube against the planar sum of the prefix, for two histories with the same
exterior (S4 bookkeeping). At one single history the torus energy and the sum over supports that meet
the cube differ by labels outside the cube; these labels do not distinguish the two histories.
Supports that meet the set B are charged to the cells of B.
-/
import FH.Hull_Geo
import FH.Cut_Energy
import FH.Clip_NP_Inset_Inc
import FH.Plus_Open
import FH.Toll_Interface
open MeasureTheory FH.C FH.PA FH.PB
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RiskH.NP.Hull
open FH.R6 FH.R6.CN FH.CY.GT Classical
open FH.RiskH.Marked (energy)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-! ### the same exterior gives weak agreement outside the cube -/
theorem time_cell (x : Pl d) (t : ℝ) :
    ∃ l : ℤ, |(pos (cellR (x,t) : RC d J)).2.2 - (t+J*l)| ≤ 1/2 := by
  unfold cellR
  dsimp only
  split_ifs with h
  · obtain ⟨k,e⟩ := TT.tj_val' J (⌊t⌋-1)
    have e : (((PA.tj J (⌊t⌋-1)).val:ℕ):ℝ) = (⌊t⌋:ℝ)-1+J*k := by exact_mod_cast e
    have f : (⌊t⌋:ℝ) = t := by have := Int.self_sub_floor t; linarith
    refine ⟨k,?_⟩
    simp only [pos,if_true]
    rw [e,f,show t-1+(J:ℝ)*k+1/2+1/2-(t+J*k) = 0 by ring]
    norm_num
  · obtain ⟨k,e⟩ := TT.tj_val' J ⌊t⌋
    have e : (((PA.tj J ⌊t⌋).val:ℕ):ℝ) = (⌊t⌋:ℝ)+J*k := by exact_mod_cast e
    have a := Int.floor_le t
    have b := Int.lt_floor_add_one t
    refine ⟨k,?_⟩
    simp only [pos]
    rw [e,if_neg (by simp),abs_le]
    constructor <;> linarith

theorem cell_in {Q : Box} {x : Pl d} {t : ℝ} (hx : inS Q x) (ht : inT Q J t) :
    (cellR (x,t) : RC d J) ∈ cls' (d:=d) (J:=J) Q := by
  obtain ⟨a,b⟩ := hx
  have p1 : (pos (cellR (x,t) : RC d J)).1 = ((x.1:ℕ):ℝ) := by
    unfold cellR; dsimp only; split_ifs <;> simp [pos]
  have p2 : (pos (cellR (x,t) : RC d J)).2.1 = ((x.2:ℕ):ℝ) := by
    unfold cellR; dsimp only; split_ifs <;> simp [pos]
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
  change |cdf d ((pos (cellR (x,t) : RC d J)).1 - _)| < _ ∧ |cdf d ((pos (cellR (x,t) : RC d J)).2.1 - _)| < _ ∧
    |cdf J ((pos (cellR (x,t) : RC d J)).2.2 - _)| < _
  rw [p1,p2]
  refine ⟨a.trans (by linarith),b.trans (by linarith),?_⟩
  obtain ⟨l,hl⟩ := time_cell (J:=J) x t
  unfold inT at ht
  have m := cdf_min (p:=(J:ℝ)) dpos ((pos (cellR (x,t) : RC d J)).2.2 - (Q.t0+Q.len/2))
    (l+round ((t-(Q.t0+Q.len/2))/J))
  refine m.trans_lt ?_
  have e : (pos (cellR (x,t) : RC d J)).2.2 - (Q.t0+Q.len/2) - J*((l+round ((t-(Q.t0+Q.len/2))/J):ℤ):ℝ) =
      ((pos (cellR (x,t) : RC d J)).2.2 - (t+J*l)) + cdf J (t-(Q.t0+Q.len/2)) := by
    unfold cdf; push_cast; ring
  rw [e]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem same_ag {Q : Box} (hl : Q.len < J) {ω ω' : HB d J} (h : SameE Q J ω.1 ω'.1)
    {S : Finset (RC d J)} (hS : Disjoint S (cls' (d:=d) (J:=J) Q)) : Edge.ag S ω ω' := by
  have out : ∀ {x : Pl d} {t : ℝ}, (cellR (x,t) : RC d J) ∈ S → ¬ (inS Q x ∧ inT Q J t) := fun m n =>
    Finset.disjoint_left.1 hS m (cell_in n.1 n.2)
  refine ⟨fun x t h0 h1 m => ⟨(ext_vl hl ω.2 ω'.2 h h0.le ((Exp_iff Q hl x h0 h1).1 (out m))).1,?_⟩,
    fun x m => h.wd x (out m)⟩
  rintro a - - ⟨u,hu,rfl⟩
  exact h.act _ fun q => out m ⟨q.2 u hu,q.1⟩

/-! ### labels selected by their supports -/
variable {s : Data} {k : ℕ} {hor : Bool}

theorem near_pick (r0 : 3000 ≤ s.q.R₀) (hv : s.Valid) (hp : s.Period k d J) (inv : TT.Inv s k d J hor)
    (p : Finset (RC d J) → Prop) {ω ω' : HB d J} (H : ∀ S, p S → Edge.ag S ω ω') :
    (∑' a, if p ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a ω ∅ 0).re else 0) =
    ∑' a, if p ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a ω' ∅ 0).re else 0 := by
  have z0 : s.R 0 = s.q.R₀ := by simp [Data.R,Cst.Rj]
  have low : ∀ i, 3000 ≤ s.R i := fun i => r0.trans (z0 ▸ radius_mono hv (Nat.zero_le i))
  have hR : 200*s.R k ≤ min (d:ℝ) J := le_min hp.hd hp.hJ
  obtain ⟨ru,-,hU,-⟩ := FH.CN.stage_iso (TT.near (d:=d) (J:=J) s.P hor (g:=s.g) (R₁:=3000) le_rfl hR) s.c s.q.R₀
    (TT.near_fam (b:=s.b) (ε:=s.q.ε) (κ:=s.c.κ) le_rfl hR) k
    (fun i hi => ⟨low i,radius_mono hv hi.le,by have := low i; linarith⟩) inv inv k le_rfl
  refine hU.bi.tsum (fun u _ => Finset.subset_univ _) (fun u _ => Finset.subset_univ _) fun u u' huu => ?_
  have e : (s.S d J hor k).1.sup u' = (s.S d J hor k).1.sup u := (hU.sub u u' huu).2.trans Finset.image_id
  change (if p ((s.S d J hor k).1.sup u) then ((s.S d J hor k).1.val u ω ∅ 0).re else 0) =
    if p ((s.S d J hor k).1.sup u') then ((s.S d J hor k).1.val u' ω' ∅ 0).re else 0
  rw [e]
  split_ifs with q
  · exact congrArg Complex.re (hU.val u u' huu (ω,∅) (ω',∅) ⟨H _ q,fun _ _ => Iff.rfl⟩ 0)
  · rfl

/-- the same for either axis, from the invariants at the first axis -/
theorem near_any (r0 : 3000 ≤ s.q.R₀) (hv : s.Valid) (hp : s.Period k d J)
    (r : Axis.Ready s.b s.cst s.F s.q s.μ s.m) (inv : TT.Inv s k d J true)
    (p : Finset (RC d J) → Prop) {ω ω' : HB d J} (H : ∀ S, p S → Edge.ag S ω ω') :
    (∑' a, if p ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a ω ∅ 0).re else 0) =
    ∑' a, if p ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a ω' ∅ 0).re else 0 := by
  have hd := hp.hd
  have hr := radius_low hv k
  have d4 : 4 ≤ d := by exact_mod_cast (show (4:ℝ) ≤ d by linarith)
  have turn : ∀ w : HB d J,
      (∑' a, if p ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a w ∅ 0).re else 0) =
      ∑' a, if p ((s.S d J true k).1.sup a) then ((s.S d J true k).1.val a w ∅ 0).re else 0 := fun w => by
    have e := Axis.same_slice s.b s.q.ε s.P hor d J s.c.κ s.g s.c s.q.R₀ k
      (fun u => r u d J hp.ed d4 inferInstance inferInstance) true p w ∅
    refine Eq.trans ?_ (e.trans ?_) <;> refine tsum_congr fun i => ?_ <;> congr
  rw [turn,turn]
  exact near_pick r0 hv hp inv p H

/-- the hull of S is the projection of X -/
def Is (X : Finset Cell) (S : Finset (RC d J)) : Prop := hul (d:=d) (J:=J) S = projection d J X
/-- the hull of S is the projection of some X in A -/
def Any (A : Finset (Finset Cell)) (S : Finset (RC d J)) : Prop := ∃ X ∈ A, Is X S

/-- a finite family of classes, each label in at most one -/
theorem classes {ι : Type*} (S : ι → Finset (RC d J)) (A : Finset (Finset Cell))
    (hq : Set.InjOn (projection d J) A) (f : ι → ℝ)
    (sm : ∀ X ∈ A, Summable fun a => if Is X (S a) then f a else 0) :
    ∑ X ∈ A, ∑' a, (if Is X (S a) then f a else 0) = ∑' a, if Any A (S a) then f a else 0 := by
  rw [← Summable.tsum_finsetSum sm]
  refine tsum_congr fun a => ?_
  split_ifs with e
  · obtain ⟨X,hX,e⟩ := e
    have z : ∀ Y ∈ A, Y ≠ X → (if Is Y (S a) then f a else 0) = 0 := fun Y hY n =>
      if_neg fun e' => n (hq hY hX (Eq.trans (Eq.symm e') e))
    rw [Finset.sum_eq_single_of_mem X hX z,if_pos e]
  · exact Finset.sum_eq_zero fun X hX => if_neg fun e' => e ⟨X,hX,e'⟩

theorem value_is (ω : HB d J) (X : Finset Cell) : classValue (s.S d J hor k).1 ω ∅ 0 (projection d J X) =
    ∑' a, if Is X ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a ω ∅ 0).re else 0 := by
  unfold classValue
  refine tsum_congr fun a => ?_
  by_cases h : hul (d:=d) (J:=J) ((s.S d J hor k).1.sup a) = projection d J X
  · rw [if_pos h,if_pos (show Is X _ from h)]
  · rw [if_neg h,if_neg (show ¬ Is X _ from h)]

/-- the price of one cell for the torus terms: the conclusion of NP.Toll.cell without marks -/
def Toll (s : Data) (k d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (ω : HB d J) (t : ℝ) : Prop :=
  ∀ z : Pl d × Fin J, (Summable fun a : (s.S d J hor k).1.ι =>
      if z ∈ hul ((s.S d J hor k).1.sup a) then ‖(s.S d J hor k).1.val a ω ∅ 0‖ else 0) ∧
    (∑' a : (s.S d J hor k).1.ι,
      if z ∈ hul ((s.S d J hor k).1.sup a) then ‖(s.S d J hor k).1.val a ω ∅ 0‖ else 0) ≤ t

theorem Toll.sum {ω : HB d J} {t : ℝ} (h : Toll s k d J hor ω t) : Summable fun a : (s.S d J hor k).1.ι =>
    if (hul ((s.S d J hor k).1.sup a)).Nonempty then ‖(s.S d J hor k).1.val a ω ∅ 0‖ else 0 := by
  refine Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => ?_)
    (summable_sum fun z (_ : z ∈ (Finset.univ : Finset (Pl d × Fin J))) => (h z).1)
  split_ifs with n
  · obtain ⟨z,hz⟩ := n
    refine le_trans (le_of_eq (if_pos hz).symm) (Finset.single_le_sum
      (f:=fun z => if z ∈ hul ((s.S d J hor k).1.sup a) then ‖(s.S d J hor k).1.val a ω ∅ 0‖ else 0)
      (fun z _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ z))
  · exact Finset.sum_nonneg fun z _ => by split_ifs <;> positivity

/-- any selection of labels with nonempty hull is summable -/
theorem Toll.pick {ω : HB d J} {t : ℝ} (h : Toll s k d J hor ω t) (p : (s.S d J hor k).1.ι → Prop)
    (hp : ∀ a, p a → (hul ((s.S d J hor k).1.sup a)).Nonempty) :
    Summable fun a => if p a then (s.S d J hor k).1.val a ω ∅ 0 else 0 := by
  refine Summable.of_norm_bounded h.sum fun a => ?_
  split_ifs with q r r
  · exact le_rfl
  · exact absurd (hp a q) r
  · rw [norm_zero]; positivity
  · rw [norm_zero]
theorem Toll.pick_re {ω : HB d J} {t : ℝ} (h : Toll s k d J hor ω t) (p : (s.S d J hor k).1.ι → Prop)
    (hp : ∀ a, p a → (hul ((s.S d J hor k).1.sup a)).Nonempty) :
    Summable fun a => if p a then ((s.S d J hor k).1.val a ω ∅ 0).re else 0 := by
  refine (Complex.reCLM.summable (h.pick p hp)).congr fun a => ?_
  split_ifs <;> rfl

/-! ### the finite set of supports -/
def Near (Q : Box) (r : ℝ) (X : Finset Cell) : Prop := Q.meets X ∧ (cdiam X:ℝ) ≤ r
theorem Near.ne {Q : Box} {r : ℝ} {X : Finset Cell} (h : Near Q r X) : X.Nonempty := by
  obtain ⟨⟨z,hz,-⟩,-⟩ := h; exact ⟨z,hz⟩

/-- the support meets the refined cube -/
def Meets (Q : Box) (S : Finset (RC d J)) : Prop := ¬ Disjoint S (cls' (d:=d) (J:=J) Q)

/-- labels near the cube whose support does not meet it -/
def Tail (A : Finset (Finset Cell)) (Q : Box) (S : Finset (RC d J)) : Prop :=
  Any A S ∧ Disjoint S (cls' (d:=d) (J:=J) Q)

def planar (s : Data) (k : ℕ) (Q : Box) (m : History) : ℝ :=
  ∑' X : Finset Cell, if Q.meets X then s.Φ k X m [] else 0

section main
variable (hv : s.Valid) (hp : s.Period k d J) (V : CbB d J) (big : 128 < V.1.s) (size : V.1.s ≤ 2*s.R k)
include hv hp big size

theorem near_fin : {X | Near V.1 (9*s.R k) X}.Finite :=
  Set.Finite.of_finite_image (f:=projection d J) (Set.toFinite _) fun _ hX _ hY e =>
    proj_inj_cube hv hp V size big hX.1 hY.1 hX.2 hY.2 e

/-- the energy at one history: the sum over the supports near the cube, minus the labels outside it -/
theorem energy_split {A : Finset (Finset Cell)} (hA : ∀ X, X ∈ A ↔ Near V.1 (9*s.R k) X)
    {ω : HB d J} {t : ℝ} (T : Toll s k d J hor ω t) :
    energy s k hor V ∅ ω = ∑ X ∈ A, classValue (s.S d J hor k).1 ω ∅ 0 (projection d J X) -
      ∑' a, if Tail A V.1 ((s.S d J hor k).1.sup a) then ((s.S d J hor k).1.val a ω ∅ 0).re else 0 := by
  let U := (s.S d J hor k).1
  have ne : ∀ {a}, Any A (U.sup a) → (hul (d:=d) (J:=J) (U.sup a)).Nonempty := by
    rintro a ⟨X,hX,e⟩
    rw [show hul (U.sup a) = projection d J X from e]
    exact ((hA X).1 hX).ne.image _
  have inj : Set.InjOn (projection d J) A := fun X hX Y hY e =>
    proj_inj_cube hv hp V size big ((hA X).1 hX).1 ((hA Y).1 hY).1 ((hA X).1 hX).2 ((hA Y).1 hY).2 e
  have lift : ∀ a, ¬ Disjoint (U.sup a) (cls' (d:=d) (J:=J) V.1) → Any A (U.sup a) := fun a h => by
    obtain ⟨X,m,c,e⟩ := support_lift hv hp V big a h
    exact ⟨X,(hA X).2 ⟨m,c⟩,e⟩
  have c0 : ∑ X ∈ A, classValue U ω ∅ 0 (projection d J X) =
      ∑' a, if Any A (U.sup a) then (U.val a ω ∅ 0).re else 0 :=
    (Finset.sum_congr rfl fun X _ => value_is ω X).trans
      (classes U.sup A inj (fun a => (U.val a ω ∅ 0).re) fun X hX => T.pick_re _ fun a e => ne ⟨X,hX,e⟩)
  have c := T.pick (fun a => Meets V.1 (U.sup a)) fun a h => ne (lift a h)
  have c1 : energy s k hor V ∅ ω =
      ∑' a, if Meets V.1 (U.sup a) then (U.val a ω ∅ 0).re else 0 := by
    have x : ((s.S d J hor k).1).on (cls' V.1) 0 ω ∅ =
        ∑' a, if Meets V.1 (U.sup a) then U.val a ω ∅ 0 else 0 := by
      unfold Pot.on
      refine tsum_congr fun a => ?_
      by_cases q : Disjoint (U.sup a) (cls' (d:=d) (J:=J) V.1)
      · rw [if_neg (show ¬ Meets V.1 _ from not_not.2 q)]; exact if_pos q
      · rw [if_pos (show Meets V.1 _ from q)]; exact if_neg q
    unfold Marked.energy
    refine (congrArg Complex.re x).trans ((Complex.re_tsum c).trans (tsum_congr fun a => ?_))
    split_ifs <;> rfl
  rw [c0,c1,← Summable.tsum_sub (T.pick_re (fun a => Any A (U.sup a)) fun a e => ne e)
    (T.pick_re (fun a => Tail A V.1 (U.sup a)) fun a e => ne e.1)]
  refine tsum_congr fun a => ?_
  by_cases q : Disjoint (U.sup a) (cls' (d:=d) (J:=J) V.1)
  · by_cases e : Any A (U.sup a)
    · rw [if_neg (show ¬ Meets V.1 _ from not_not.2 q),if_pos e,if_pos (show Tail A V.1 _ from ⟨e,q⟩),sub_self]
    · rw [if_neg (show ¬ Meets V.1 _ from not_not.2 q),if_neg e,if_neg (show ¬ Tail A V.1 _ from fun x => e x.1),sub_self]
  · rw [if_pos (show Meets V.1 _ from q),if_pos (lift a q),if_neg (show ¬ Tail A V.1 _ from fun x => q x.2),sub_zero]

theorem planar_sum {A : Finset (Finset Cell)} (hA : ∀ X, X ∈ A ↔ Near V.1 (9*s.R k) X) (m : History) :
    planar s k V.1 m = ∑ X ∈ A, s.Φ k X m [] := by
  unfold planar
  rw [tsum_eq_sum (s:=A) fun X hX => ?_]
  · exact Finset.sum_congr rfl fun X hX => if_pos ((hA X).1 hX).1
  · split_ifs with q
    · exact phi_zero hv fun c => hX ((hA X).2 ⟨q,c.2⟩)
    · rfl

/-- **the comparison**, with free prices per cell for the planar terms (p) and the torus terms (t) -/
theorem compare_at (r0 : 3000 ≤ s.q.R₀) (r : Axis.Ready s.b s.cst s.F s.q s.μ s.m) (inv : TT.Inv s k d J true) (B : Finset Cell) {w0 w1 : HB d J}
    (same : SameE V.1 J w1.1 w0.1) {p t t' : ℝ} (T0 : Toll s k d J hor w0 t') (T1 : Toll s k d J hor w1 t)
    {h m : History}
    (P : ∀ z (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) → ∑ X ∈ T, |s.Φ k X m []| ≤ p)
    (h0 : ∀ X, X.Nonempty → V.1.meets X → (cdiam X:ℝ) ≤ 9*s.R k →
      s.Φ k X h [] = classValue (s.S d J hor k).1 w0 ∅ 0 (projection d J X))
    (hm : ∀ X, X.Nonempty → V.1.meets X → (cdiam X:ℝ) ≤ 9*s.R k → Disjoint B X →
      s.Φ k X m [] = classValue (s.S d J hor k).1 w1 ∅ 0 (projection d J X)) :
    |(energy s k hor V ∅ w1 - planar s k V.1 m) - (energy s k hor V ∅ w0 - planar s k V.1 h)| ≤ (p+t)*B.card := by
  let A := (near_fin hv hp V big size).toFinset
  have hA : ∀ X, X ∈ A ↔ Near V.1 (9*s.R k) X := fun X => Set.Finite.mem_toFinset _
  let cv := fun (w : HB d J) X => classValue (s.S d J hor k).1 w ∅ 0 (projection d J X)
  have hl : V.1.len < J := by
    have e : V.1.len = V.1.s := V.2.1.2.2.2
    have := V.2.2.2.2.1
    linarith
  have rest := near_any (hor:=hor) r0 hv hp r inv (Tail A V.1) (ω:=w1) (ω':=w0) fun S q => same_ag hl same q.2
  have z0 : ∑ X ∈ A, classValue (s.S d J hor k).1 w0 ∅ 0 (projection d J X) = ∑ X ∈ A, s.Φ k X h [] :=
    Finset.sum_congr rfl fun X hX => (h0 X ((hA X).1 hX).ne ((hA X).1 hX).1 ((hA X).1 hX).2).symm
  rw [energy_split hv hp V big size hA T1,energy_split hv hp V big size hA T0,rest,
    planar_sum hv hp V big size hA,planar_sum hv hp V big size hA,z0]
  have e : ∀ x y z u : ℝ, (x-y-z)-(u-y-u) = x-z := fun x y z u => by ring
  rw [e,← Finset.sum_sub_distrib]
  -- only the supports that meet B remain
  have bound : ∀ X ∈ A, |cv w1 X - s.Φ k X m []| ≤ ∑ z ∈ B, if z ∈ X then |cv w1 X|+|s.Φ k X m []| else 0 := by
    intro X hX
    have nn : ∀ z ∈ B, 0 ≤ if z ∈ X then |cv w1 X|+|s.Φ k X m []| else 0 := fun z _ => by split_ifs <;> positivity
    by_cases q : Disjoint B X
    · rw [show cv w1 X = _ from (hm X ((hA X).1 hX).ne ((hA X).1 hX).1 ((hA X).1 hX).2 q).symm,sub_self,abs_zero]
      exact Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
    · obtain ⟨z,hz,hzX⟩ := Finset.not_disjoint_iff.1 q
      refine (abs_sub _ _).trans ((le_of_eq (if_pos hzX).symm).trans (Finset.single_le_sum nn hz))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum bound).trans ?_)
  rw [Finset.sum_comm,mul_comm,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
  rw [← Finset.sum_filter,Finset.sum_add_distrib,add_comm]
  refine add_le_add (P z _ fun X hX => (Finset.mem_filter.1 hX).2) ?_
  -- the torus terms through z
  have sub : ∀ X ∈ A.filter (z ∈ ·), X ∈ A := fun X hX => (Finset.mem_filter.1 hX).1
  let U := (s.S d J hor k).1
  let A' := A.filter (z ∈ ·)
  have ne : ∀ {a}, Any A' (U.sup a) → (hul (d:=d) (J:=J) (U.sup a)).Nonempty := by
    rintro a ⟨X,hX,e⟩
    rw [show hul (U.sup a) = projection d J X from e]
    exact ((hA X).1 (sub X hX)).ne.image _
  have inj : Set.InjOn (projection d J) A' := fun X hX Y hY e =>
    proj_inj_cube hv hp V size big ((hA X).1 (sub X hX)).1 ((hA Y).1 (sub Y hY)).1
      ((hA X).1 (sub X hX)).2 ((hA Y).1 (sub Y hY)).2 e
  have ns : ∀ p : U.ι → Prop, (∀ a, p a → (hul (U.sup a)).Nonempty) →
      Summable fun a => if p a then ‖U.val a w1 ∅ 0‖ else 0 := fun p hp' => by
    refine (T1.pick p hp').norm.congr fun a => ?_
    split_ifs
    · rfl
    · exact norm_zero
  calc
    _ ≤ ∑ X ∈ A', ∑' a, (if Is X (U.sup a) then ‖U.val a w1 ∅ 0‖ else 0) := by
      refine Finset.sum_le_sum fun X hX => ?_
      change |classValue (s.S d J hor k).1 w1 ∅ 0 (projection d J X)| ≤ _
      rw [value_is,← Real.norm_eq_abs]
      refine tsum_of_norm_bounded (ns (fun a => Is X (U.sup a)) fun a e => ne ⟨X,hX,e⟩).hasSum fun a => ?_
      split_ifs
      · exact Complex.abs_re_le_norm _
      · rw [norm_zero]
    _ = ∑' a, if Any A' (U.sup a) then ‖U.val a w1 ∅ 0‖ else 0 :=
      classes U.sup A' inj (fun a => ‖U.val a w1 ∅ 0‖) fun X hX => ns _ fun a e => ne ⟨X,hX,e⟩
    _ ≤ _ := by
      refine Summable.tsum_le_tsum (fun a => ?_) (ns _ fun a e => ne e) (T1 (reduceCell d J z)).1
      by_cases q : Any A' (U.sup a)
      · have r : reduceCell d J z ∈ hul (d:=d) (J:=J) (U.sup a) := by
          obtain ⟨X,hX,e⟩ := q
          rw [show hul (U.sup a) = projection d J X from e]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hX).2
        rw [if_pos q]
        exact (if_pos r).symm.le
      · rw [if_neg q]
        split_ifs <;> positivity
    _ ≤ t := (T1 _).2
end main

/-- **the form agreed with the consumer (group lcb)** -/
theorem compare (hv : s.Valid) (hp : s.Period k d J) (prev : ∀ j < k, General.Good s j)
    (r0 : 3000 ≤ s.q.R₀) (r : Axis.Ready s.b s.cst s.F s.q s.μ s.m) (inv : TT.Inv s k d J true) (V : CbB d J) (big : 128 < V.1.s) (size : V.1.s ≤ 2*s.R k)
    (B : Finset Cell) {w0 w1 : HB d J} (same : SameE V.1 J w1.1 w0.1)
    (f0 : General.Fine s.g w0.1) (f1 : General.Fine s.g w1.1) {h m : History}
    (h0 : ∀ X, X.Nonempty → V.1.meets X → (cdiam X:ℝ) ≤ 9*s.R k →
      s.Φ k X h [] = classValue (s.S d J hor k).1 w0 ∅ 0 (projection d J X))
    (hm : ∀ X, X.Nonempty → V.1.meets X → (cdiam X:ℝ) ≤ 9*s.R k → Disjoint B X →
      s.Φ k X m [] = classValue (s.S d J hor k).1 w1 ∅ 0 (projection d J X)) :
    |(energy s k hor V ∅ w1 - planar s k V.1 m) - (energy s k hor V ∅ w0 - planar s k V.1 h)| ≤ 9/80*B.card := by
  have zero : ∀ X ω, s.Φ 0 X ω [] = 0 := fun X ω => FH.R6.prefB_zero _ _ _ _ _
  refine (compare_at hv hp V big size r0 r inv B same
    (fun z => NP.Toll.cell hv prev hp hor z f0 ∅) (fun z => NP.Toll.cell hv prev hp hor z f1 ∅)
    (fun z T hT => through_cell hv.hc hv.h1 hv.ho zero (Inset.inc hv prev) m z T hT) h0 hm).trans (le_of_eq ?_)
  norm_num
end FH.RiskH.NP.Hull
#print axioms FH.RiskH.NP.Hull.compare_at
#print axioms FH.RiskH.NP.Hull.compare
