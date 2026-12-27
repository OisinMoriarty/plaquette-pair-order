/-
The lifted torus history shows the same data in a support and in each of
its period translates, as long as both lie in the finite window.
-/
import FH.P84T_Marks
import FH.PB_Out
open MeasureTheory
set_option linter.constructorNameAsVariable false
noncomputable section
namespace P84T
open FH FHG FH.HX.Cu Classical
open FH.R4 hiding Srt
open FH.P84A
variable {d J : ℕ} {V : Box} {T : List Timed} {i j : PA.KT d} {X : Finset Cell}
  {o : Offset} {h : History} {x : Site} {a : Site} {k : ℤ}

def later (k : ℤ) (q : En) : En := (q.1+k,q.2)

theorem units_shift (a : Site) (k : ℤ) (x : Site) (p : Timed) :
    UV (x+a) ⟨p.t+k,p.us.map (Unit1.shift a),p.pin⟩ = (UV x p).map (later k) := by
  unfold UV
  rw [List.filter_map,List.map_map,List.map_map]
  have e : ((fun u : Unit1 => decide (u.x = x+a)) ∘ Unit1.shift a) =
      fun u => decide (u.x = x) := by
    funext u
    have q : (Unit1.shift a u).x = u.x+a := rfl
    simp only [Function.comp_apply,q,add_left_inj]
  rw [e]
  rfl

theorem entries_shift (h : History) (a : Site) (k : ℤ) (x : Site) :
    TV (h.shift a k).acts (x+a) = (TV h.acts x).map (later k) := by
  unfold TV History.shift
  rw [List.flatMap_map,List.map_flatMap]
  exact List.flatMap_congr fun p _ => units_shift a k x p

theorem chain_later (k : ℤ) (l : List En) (c : Letter) : chain (l.map (later k)) c = chain l c := by
  induction l generalizing c with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons,chain,later,ih]

theorem nice_shift (n : Nice h) (a : Site) (k : ℤ) : Nice (h.shift a k) := by
  have back (x : Site) : x-a+a = x := sub_add_cancel _ _
  have filt (x : Site) (p : Timed) : ((p.us.map (Unit1.shift a)).filter
      fun u => decide (u.x = x)) = (p.us.filter fun u => decide (u.x = x-a)).map (Unit1.shift a) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun u _ => ?_
    have q : (Unit1.shift a u).x = u.x+a := rfl
    simp only [Function.comp_apply,q,eq_sub_iff_add_eq]
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · intro p hp
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hp
    have r := n.one (x-a) p m
    dsimp only
    rw [filt,List.length_map]
    exact r
  · have r := n.dst (x-a)
    unfold FH.R4.Dst at r ⊢
    unfold History.shift
    rw [List.pairwise_map]
    refine r.imp ?_
    intro p q z u v e
    have touch {p : Timed} (w : ∃ u ∈ p.us.map (Unit1.shift a), u.x = x) :
        ∃ u ∈ p.us, u.x = x-a := by
      obtain ⟨u,hu,e⟩ := w
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact ⟨v,hv,eq_sub_iff_add_eq.mpr e⟩
    exact z (touch u) (touch v) (add_right_cancel e)
  · have e := entries_shift h a k (x-a)
    rw [back] at e
    rw [e]
    unfold FH.R4.Srt
    rw [List.pairwise_map]
    exact (n.srt (x-a)).imp fun z => add_lt_add_right z _
  have e := entries_shift h a k (x-a)
  rw [back] at e
  obtain ⟨c,hc⟩ := n.rn (x-a)
  refine ⟨c,?_⟩
  rw [e,chain_later]
  exact hc

theorem agree_cells {h h' : History} (n : Nice h) (n' : Nice h')
    (w : ∀ z ∈ X, ∀ t ∈ cellTime z.2, wordAt h.w h.acts t z.1 = wordAt h'.w h'.acts t z.1)
    (e : ∀ z ∈ X, ∀ v : En, v.1 ∈ cellTime z.2 → (v ∈ TV h.acts z.1 ↔ v ∈ TV h'.acts z.1)) :
    AgreeOn X h h' := by
  intro z hz
  refine ⟨w z hz,?_⟩
  have a := list_TV (n.one z.1) (cellTime z.2)
  have b := list_TV (n'.one z.1) (cellTime z.2)
  have q : (TV h.acts z.1).filter (fun q => decide (q.1 ∈ cellTime z.2)) =
      (TV h'.acts z.1).filter (fun q => decide (q.1 ∈ cellTime z.2)) := by
    refine FH.R4.Srt.eq ((n.srt z.1).filter _) ((n'.srt z.1).filter _) fun v => ?_
    simp only [List.mem_filter,decide_eq_true_eq]
    exact and_congr_left fun m => e z hz v m
  rw [q] at a
  refine Eq.trans ?_ ((a.trans b.symm).trans ?_) <;> congr!

theorem entry_cover (g : Regular d J T) (hd : 0 < d) (hJ : 0 < J) (hx : winS d x)
    {v : En} (ht : covered J v.1) (w : Word) :
    v ∈ TV (liftH d J w T).acts x ↔ ∃ k : ℤ, ∃ q ∈ TV (primary d T) (redT d x), shE J k q = v := by
  rw [lift_acts,g.mem_lift hd,and_iff_right hx]
  refine exists_congr fun k => ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨q,hq,rfl⟩ := h
  have r := g.times hq
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  have e : ⌊(shE J k q).1/J⌋ = k := by
    rw [Int.floor_eq_iff,le_div_iff₀ j,div_lt_iff₀ j]
    change (k:ℝ)*J ≤ q.1+k*J ∧ q.1+k*J < (k+1)*J
    constructor <;> linarith [r.1,r.2]
  exact e ▸ floor_in_periods hJ ht

theorem history_period (g : Regular d J T) (hd : 0 < d) (hJ : 0 < J)
    (c : run (primary d T) (perW i) = some (perW i))
    (x0 : Exposed d J X) (x1 : Exposed d J (shiftCells (spaceT d o) (clockT J o) X)) :
    AgreeOn (shiftCells (spaceT d o) (clockT J o) X)
      ((liftH d J (perW i) T).shift (spaceT d o) (clockT J o)) (liftH d J (perW i) T) := by
  have n := g.nice_cover hd hJ c
  refine agree_cells (nice_shift n _ _) n ?_ ?_
  · intro z' hz t ht
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp hz
    have q : t - (clockT J o:ℝ) ∈ cellTime z.2 := by
      constructor <;> have := ht.1 <;> have := ht.2 <;> push_cast at * <;> linarith
    have b : t-(clockT J o:ℝ)+(clockT J o:ℝ) = t := sub_add_cancel _ _
    have a := FH.PB.wordAt_shift (spaceT d o) (clockT J o) (liftH d J (perW i) T) (t-clockT J o) z.1
    rw [b] at a
    refine a.trans ?_
    have h1 := x1 _ hz
    have k := g.word_lift hd hJ c h1.1 (h1.time ht)
    refine Eq.trans ?_ k.symm
    refine (g.word_lift hd hJ c (x0 _ m).1 ((x0 _ m).time q)).trans ?_
    change _ = wordAt _ _ _ (redT d (z.1+spaceT d o))
    rw [red_space,← reduce_clock hJ o (t-clockT J o),b]
  · intro z' hz v hv
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp hz
    have h1 : WindowC d J (z.1+spaceT d o,z.2+clockT J o) := x1 _ hz
    have h0 := x0 _ m
    change v ∈ TV _ (z.1+spaceT d o) ↔ v ∈ TV _ (z.1+spaceT d o)
    rw [entries_shift,entry_cover g hd hJ h1.1 (h1.time hv),red_space,List.mem_map]
    constructor
    · rintro ⟨q,hq,rfl⟩
      have b : q.1 ∈ cellTime z.2 := by
        have := hv.1; have := hv.2
        simp only [later] at *
        push_cast at *
        constructor <;> linarith
      obtain ⟨k,r,hr,rfl⟩ := (entry_cover g hd hJ h0.1 (h0.time b) _).mp hq
      refine ⟨k+o.2.2,r,hr,Prod.ext ?_ rfl⟩
      simp only [shE,later,clockT]
      push_cast
      ring
    · rintro ⟨k,r,hr,rfl⟩
      have b : (shE J (k-o.2.2) r).1 ∈ cellTime z.2 := by
        have := hv.1; have := hv.2
        simp only [shE,clockT] at *
        push_cast at *
        constructor <;> linarith
      refine ⟨shE J (k-o.2.2) r,(entry_cover g hd hJ h0.1 (h0.time b) _).mpr ⟨_,r,hr,rfl⟩,
        Prod.ext ?_ rfl⟩
      simp only [shE,later,clockT]
      push_cast
      ring

#print axioms nice_shift
#print axioms agree_cells
#print axioms entry_cover
#print axioms history_period
end P84T
