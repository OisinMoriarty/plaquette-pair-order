/-
A flag of a torus history is a flag of the local history in its yard. The
local history is valid for the local graph, and its clock bill is not larger.
-/
import FH.P84B_Yard
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.P84A FH.BP
open FH.P84R (Dom fixedPhase recordAt)
open FH.RiskH.Translate hiding sites
abbrev rk0 := W.rkF (K.rkK b₀)

variable {d J n : ℕ} {G M : FHG.Graph} {R V : Box} {x : V3} {r τ : ℝ} {K : List Timed}
  {L I ℓ : List Ev} {i j : PA.KT d} {P : Params} {H : ℝ≥0∞} {F : FHG.Flag}

theorem half_form {V : Box} {L : List Ev} {a : Action} (h : a ∈ hv V L) :
    a.u.x ∈ V.sites ∧ V.t0 < a.t ∧ a.t < V.t1 ∧ a.kind = .half := by
  have t := half_info h
  exact ⟨t.1.1,t.1.2.1,t.1.2.2,t.2⟩

theorem formed (S : Seat d J V G M K) (m : MixT d J V L I ℓ) (f : Generic J V G ℓ)
    (v : Ready d J V G ℓ i j) : WellFormed V (Seat.self m f v).bare := by
  have ext := S.outer m f v
  let D := expanded d J L
  let B : Finset Site := D.toFinset.biUnion fun y => (y.2.units.map (·.x)).toFinset
  have ok : ∀ z, ((pack D).2.2 z).ok B := by
    intro z
    let y := D.get z
    have hy : y ∈ D := D.get_mem z
    have mem (u) (hu : u ∈ y.2.units) : u.x ∈ B := Finset.mem_biUnion.mpr
      ⟨y,List.mem_toFinset.mpr hy,List.mem_toFinset.mpr (List.mem_map_of_mem hu)⟩
    obtain ⟨o,_,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨w,hw,e⟩ := List.mem_map.mp h
    have l := ext.ok w hw
    change y.2.ok B
    rw [← e] at mem ⊢
    obtain ⟨t,q⟩ := w
    cases q with
    | pin x a b => exact ⟨mem ⟨_,a,b⟩ List.mem_cons_self,l.2⟩
    | move x o a b a' b' =>
      exact ⟨mem ⟨_,a,a'⟩ List.mem_cons_self,
        mem ⟨_,b,b'⟩ (List.mem_cons_of_mem _ List.mem_cons_self),l.2⟩
  intro a ha
  have e : hv V D = FH.halves V (pack D) := by
    have := FH.HX.Cu.halves_hv V (pack D).2.1 (pack D).2.2
    rw [show List.ofFn (fun i => ((pack D).2.1 i,(pack D).2.2 i)) = D from unroll_pack D] at this
    exact this.symm
  have ha' : a ∈ FH.halves V (pack D) := e ▸ ha
  obtain ⟨k,s,t0,t1,fc,dn,ft,r⟩ := W.half_ok ok ha'
  refine ⟨s,t0,t1,fun _ => ⟨fc,dn⟩,fun _ => ?_⟩
  revert fc r ft
  cases a.f <;> intro fc ft r <;> simp only [faceFoot] at ft <;>
    first | exact ⟨ft,fun _ => r⟩ | exact ft

theorem unadded (S : Seat d J V G M K) (m : MixT d J V L I ℓ) (f : Generic J V G ℓ)
    (v : Ready d J V G ℓ i j) : (Seat.self m f v).bare.added = [] := by
  refine List.filter_eq_nil_iff.mpr fun a ha => ?_
  simp [(Seat.self m f v).plain_bare a ha]

theorem sound (S : Seat d J V G M K) (m : MixT d J V L I ℓ) (f : Generic J V G ℓ)
    (v : Ready d J V G ℓ i j) :
    FH.BP.Valid V (Seat.self m f v).bare (FH.T.tG M) (pack I) := by
  have h := S.valid m f v
  refine ⟨fun z => h.1 _ (I.get_mem z),?_⟩
  obtain ⟨w,a,_⟩ := h.2
  refine ⟨w,?_⟩
  have e := rec_pres (Seat.self m f v).plain_bare V M (pack I).2.1 (pack I).2.2
  rw [show lst (pack I).2.1 (pack I).2.2 = I from unroll_pack I] at e
  rw [FH.T.presG_eq]
  exact (congrArg (fun l => run l _) e).trans a

theorem related (S : Seat d J V G M K) (m : MixT d J V L I ℓ) (f : Generic J V G ℓ)
    (v : Ready d J V G ℓ i j) (q : FH.QG.SH.MF.Nest V R) :
    Related R 0 0 (recordAt (path d J G i ℓ) actual M R)
      (FHG.candRec actual ⟨V,(Seat.self m f v).bare,M,pack I,false⟩ R) := by
  have e : ℓ = lst (pack ℓ).2.1 (pack ℓ).2.2 := (unroll_pack ℓ).symm
  have w (t : ℝ) := rec_word (Seat.self m f v).plain_bare V M (pack I).2.1 (pack I).2.2 t
  rw [show lst (pack I).2.1 (pack I).2.2 = I from unroll_pack I] at w
  have li : (path d J G i ℓ).lift = FHG.liftH d J (FHG.perW i) (base G ℓ) := by
    have := rec_lift d J G i (pack ℓ).2.1 (pack ℓ).2.2
    rwa [← e] at this
  have hs : FHG.halves R (path d J G i ℓ).liftFl = halvesT d J R ℓ := by
    have := rec_halves d J G i (pack ℓ).2.1 (pack ℓ).2.2 R
    rwa [← e] at this
  have ends : R.t0 ≤ R.t1 := by unfold Box.t1; linarith [R.hlen]
  have go (t : ℝ) (a : R.t0 ≤ t) (b : t ≤ R.t1) (x : Site) (hx : x ∈ R.sites) :
      wordAt (path d J G i ℓ).lift.w (path d J G i ℓ).lift.acts t x =
        (recordM V (Seat.self m f v).bare M (pack I).2.1 (pack I).2.2).word t x := by
    rw [w,li]
    exact S.word m f v (q.hold hx).1 ⟨q.t0.trans_le a,b.trans_lt q.t1⟩
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_⟩
  · rw [add_zero]; exact (go _ le_rfl ends x hx).symm
  · rw [add_zero]; exact (go _ ends le_rfl x hx).symm
  · rw [show move 0 0 = id from funext move_zero,List.map_id]
    refine List.Perm.append_right _ ?_
    rw [hs]
    have k := FH.HX.Cu.halves_hv R (pack I).2.1 (pack I).2.2
    rw [show List.ofFn (fun i => ((pack I).2.1 i,(pack I).2.2 i)) = I from unroll_pack I] at k
    exact (List.Perm.of_eq k).trans (S.halves m f v q).symm

theorem flag_read (S : Seat d J V G M K) (m : MixT d J V L I ℓ) (f : Generic J V G ℓ)
    (v : Ready d J V G ℓ i j) (F : FHG.Flag) (hr : 0 ≤ F.r)
    (q : ∀ R, Reads F R → FH.QG.SH.MF.Nest V R) :
    F.probR P H (recordAt (path d J G i ℓ) actual M) =
      (FH.T.tF F).prob rk0 P H ⟨V,(Seat.self m f v).bare,FH.T.tG M,pack I,false⟩ := by
  have a := FH.T.prob_eq rk0 P H F ⟨V,(Seat.self m f v).bare,M,pack I,false⟩
  refine Eq.trans ?_ a.symm
  exact (same_test hr fun R h => related S m f v (q R h)).symm

theorem period_mem (p : P84A.Place d J V) {s : ℝ} (h : V.t0 < s ∧ s < V.t1) {S : List ℝ}
    (m : s ∈ S) : reduceTime J s ∈ ring J V S := by
  have J0 : (0:ℝ) < J := by exact_mod_cast p.hJ
  have a : (-1:ℤ) ≤ ⌊s/J⌋ := Int.le_floor.mpr (by
    rw [le_div_iff₀ J0]; push_cast; linarith [h.1,p.lo])
  have b : ⌊s/J⌋ < 2 := Int.floor_lt.mpr (by
    rw [div_lt_iff₀ J0]; push_cast; linarith [h.2,p.hi])
  refine List.mem_flatMap.mpr ⟨⌊s/J⌋,?_,List.mem_map_of_mem (List.mem_cons_of_mem _ m)⟩
  generalize ⌊s/(J:ℝ)⌋ = k at a b
  simp; omega

theorem local_simplex (m : MixT d J V L I ℓ) : (pack I).2.1 ∈ simplex V (pack I).1 :=
  ⟨fun a b h => List.pairwise_iff_get.mp m.inner_order a b h,
    fun z => (m.kept _ (I.get_mem z)).2⟩

theorem avoids (p : P84A.Place d J V) (m : MixT d J V L I ℓ) {S : List ℝ}
    (h : ∀ y ∈ ℓ, y.1 ∉ ring J V S) (z) : (pack I).2.1 z ∉ S := by
  intro c
  have k := I.get_mem z
  exact h (reduceEv d J (I.get z)) (m.perm.mem_iff.mpr
    (List.mem_append_right _ (List.mem_map_of_mem k))) (period_mem p (m.kept _ k).2 c)

theorem full_edges {A : Fold d J G} {W : Window G} (C : Cut A W V) :
    FH.nFull V (FH.T.tG (Cut.localG A W)) ≤ G.E := by
  have e : FH.nFull V (FH.T.tG (Cut.localG A W)) = FHG.nFull V (Cut.localG A W) := by
    unfold FH.nFull FHG.nFull
    congr 1
    exact Finset.filter_congr fun e _ => by rw [FH.T.full_eq]
  rw [e,C.full_count]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

#print axioms formed
#print axioms sound
#print axioms flag_read
#print axioms full_edges
end P84B
