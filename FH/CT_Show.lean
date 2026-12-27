/-
Prescribed local histories in the normalized windows of two tori: words,
seen units, occurring actions, existence, and markers.
-/
import FH.CT_Isom
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FH.R6 FH.CN
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L} {X : Finset Cell} {h : History} {t : ℝ}

abbrev hs (d J : ℕ) (X : Finset Cell) (h : History) : History := h.shift (sA d X) (sT J X)

def at' (d : ℕ) (X : Finset Cell) (x : Site) : Site := (x.1+(sA d X).1,x.2+(sA d X).2)

section
variable (hA : A.Standard X) (hB : B.Standard X)
include hA hB

omit hB in
lemma spot {x : Site} {i : ℤ} (m : (x,i) ∈ X) :
    A.Deep (at' d X x) ∧ A.Focus (tp d (at' d X x)) ∧ A.t.Core (i+sT J X) := by
  have q : ((at' d X x),i+sT J X) ∈ Sc d J X := Finset.mem_image_of_mem _ m
  obtain ⟨a,b,c⟩ := hA.coords q
  refine ⟨⟨a.wide,b.wide⟩,⟨?_,?_⟩,c⟩
  · change A.s.Core ((tj d (at' d X x).1).val:ℤ); rw [project a]; exact a
  · change A.s.Core ((tj d (at' d X x).2).val:ℤ); rw [project b]; exact b

lemma place {x : Site} {i : ℤ} (m : (x,i) ∈ X) :
    A.s.xy B.s (tp d (at' d X x)) = tp e (at' e X x) := by
  rw [(spot hA m).1.xy B]
  congr 1
  have := hA.deltas hB
  exact Prod.ext ((add_assoc _ _ _).trans (congrArg (x.1+·) this.1))
    ((add_assoc _ _ _).trans (congrArg (x.2+·) this.2.1))

lemma lag : ((sT J X:ℤ):ℝ) + (A.t.off B.t:ℝ) = (sT K X:ℤ) := by exact_mod_cast (hA.deltas hB).2.2

lemma seen_go {v} (s : seen d (Sc d J X) (hs d J X h) t v) :
    A.Focus v.1 ∧ seen e (Sc e K X) (hs e K X h) (t+A.t.off B.t) (A.single B v) := by
  obtain ⟨_,hb,q,_,hu,m,rfl⟩ := s
  obtain ⟨b,hb',rfl⟩ := List.mem_map.1 hb
  obtain ⟨u,hu',rfl⟩ := List.mem_map.1 hu
  dsimp only at q
  subst q
  rw [Int.floor_add_intCast] at m
  have m := mem_shift.1 m
  refine ⟨(spot hA m).2.1,_,List.mem_map_of_mem hb',?_,u.shift (sA e X),List.mem_map_of_mem hu',?_,?_⟩
  · dsimp only; rw [add_assoc,lag hA hB]
  · rw [add_assoc,lag hA hB,Int.floor_add_intCast]; exact mem_shift.2 m
  · exact Prod.ext (place hA hB m) rfl

lemma pin_go (s : seenP (Sc d J X) (hs d J X h) t) :
    seenP (Sc e K X) (hs e K X h) (t+A.t.off B.t) := by
  obtain ⟨_,hb,q,p,_,hu,m⟩ := s
  obtain ⟨b,hb',rfl⟩ := List.mem_map.1 hb
  obtain ⟨u,hu',rfl⟩ := List.mem_map.1 hu
  dsimp only at q
  subst q
  rw [Int.floor_add_intCast] at m
  have m := mem_shift.1 m
  refine ⟨_,List.mem_map_of_mem hb',?_,p,u.shift (sA e X),List.mem_map_of_mem hu',?_⟩
  · dsimp only; rw [add_assoc,lag hA hB]
  · rw [add_assoc,lag hA hB,Int.floor_add_intCast]; exact mem_shift.2 m

omit hA hB in
lemma single_back (B : Tile e K L) {v : Pl d × Letter × Letter} (s : v.1 ∈ A.s.sites) :
    B.single A (A.single B v) = v := Prod.ext (xy_back B s) rfl

omit hA hB in
lemma pinned (A : Tile d J L) (B : Tile e K L) (x : EvT d) :
    isPn (Sum.inl (A.carry B x) : Ac e) = isPn (Sum.inl x : Ac d) := by
  obtain ⟨x,hx⟩ := x
  cases x <;> rfl

lemma ev_go {x : EvT d} (s : isEv (Sc d J X) (hs d J X h) t x) :
    A.Safe (.inl x) ∧ isEv (Sc e K X) (hs e K X h) (t+A.t.off B.t) (A.carry B x) := by
  have sf : A.Safe (.inl x) := fun u hu => (seen_go hA hB ((s.1 u).1 hu)).1.site
  have un : uo (Sum.inl (A.carry B x) : Ac e) = (uo (Sum.inl x : Ac d)).map (A.single B) := sf.units B
  refine ⟨sf,fun v => ?_,?_⟩
  · rw [un]
    constructor
    · intro m
      obtain ⟨u,hu,rfl⟩ := List.mem_map.1 m
      exact (seen_go hA hB ((s.1 u).1 hu)).2
    · intro m
      obtain ⟨f,g⟩ := seen_go hB hA m
      rw [t_back] at g
      exact List.mem_map.2 ⟨_,(s.1 _).2 g,single_back A f.site⟩
  · rw [pinned,s.2]
    exact ⟨pin_go hA hB,fun m => by have := pin_go hB hA m; rwa [t_back] at this⟩

lemma occ_go {a : Ac d} (s : Occ (Sc d J X) (hs d J X h) t a) :
    A.Safe a ∧ Occ (Sc e K X) (hs e K X h) (t+A.t.off B.t) (A.act B a) := by
  cases a with
  | inl x => exact ev_go hA hB s
  | inr p =>
    obtain ⟨no,v,sv,rfl⟩ := s
    obtain ⟨f,g⟩ := seen_go hA hB sv
    refine ⟨fun u hu => ?_,fun ⟨x,hx⟩ => no ⟨_,by have := (ev_go hB hA hx).2; rwa [t_back] at this⟩,_,g,rfl⟩
    simp only [uo,List.mem_singleton] at hu
    subst hu; exact f.site

lemma word_go {x : Site} (m : ∃ i, (x,i) ∈ X) :
    wordAt (hs d J X h).w (hs d J X h).acts t (at' d X x) =
      wordAt (hs e K X h).w (hs e K X h).acts (t+A.t.off B.t) (at' e X x) := by
  have a := wordAt_shift (sA d X) (sT J X) h (t-sT J X) x
  have b := wordAt_shift (sA e X) (sT K X) h (t-sT J X) x
  rw [sub_add_cancel] at a
  have q : t - (sT J X:ℝ) + (sT K X:ℝ) = t + A.t.off B.t := by rw [← lag hA hB]; ring
  rw [q] at b
  exact a.trans b.symm

omit hB in
/-- observed times and sites lie in the central band -/
lemma visible {z : Cell} (m : z ∈ Sc d J X) (g : t ∈ cellTime z.2) :
    ∃ x i, (x,i) ∈ X ∧ z = (at' d X x,i+sT J X) ∧ A.t.Band t := by
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.1 m
  refine ⟨x,i,hx,rfl,?_⟩
  have c := (spot hA hx).2.2
  have c₁ : (A.t.o:ℝ) ≤ ((i+sT J X:ℤ):ℝ) := by exact_mod_cast c.1
  have c₂ : ((i+sT J X:ℤ):ℝ) ≤ A.t.o+(L:ℝ) := by exact_mod_cast c.2
  have g₁ : ((i+sT J X:ℤ):ℝ) ≤ t := g.1
  have g₂ : t < ((i+sT J X:ℤ):ℝ)+1 := g.2
  exact ⟨by linarith,by linarith⟩

/-- a history on the first torus that shows `h` gives one on the second -/
theorem exists_go (w : ∃ ω : HB d J, Shw (Sc d J X) (hs d J X h) ω) :
    ∃ ω' : HB e K, Shw (Sc e K X) (hs e K X h) ω' := by
  obtain ⟨ω,H⟩ := w
  refine ⟨⟨A.clip B ω.1,clip_can A B ω.2⟩,?_⟩
  intro z hz t' ht'
  obtain ⟨x,i,hx,rfl,bd⟩ := visible hB hz ht'
  -- time on the first torus
  let t := t' + (B.t.off A.t:ℝ)
  have et : t + (A.t.off B.t:ℝ) = t' := t_back B A t'
  have lg : ((sT K X:ℤ):ℝ) + (B.t.off A.t:ℝ) = (sT J X:ℤ) := lag hB hA
  have ht : t ∈ cellTime (i+sT J X) := by
    have a : ((i+sT K X:ℤ):ℝ) ≤ t' := ht'.1
    have b : t' < ((i+sT K X:ℤ):ℝ)+1 := ht'.2
    push_cast at a b
    constructor <;> push_cast <;> simp only [t] <;> linarith
  have mz : (at' d X x,i+sT J X) ∈ Sc d J X := Finset.mem_image_of_mem _ hx
  obtain ⟨_,_,_,_,bd₁⟩ := visible hA mz ht
  obtain ⟨H₁,H₂⟩ := H _ mz t ht
  have fo := (spot hA hx).2.1
  have pl := place hA hB hx
  dsimp only
  constructor
  · rw [← pl,← et,← clip_word B ω.2 fo bd₁,H₁]
    rw [word_go hA hB ⟨i,hx⟩]
  · intro a ha
    rw [← pl] at ha
    constructor
    · intro m
      obtain ⟨sf,g⟩ := clip_back A B ω.1 (A.s.xy B.s (tp d (at' d X x))) t' a ha m
      have oc := (H₂ _ (by
        have := sf.fwd A
        have u := ha
        obtain ⟨u,hu,q⟩ := u
        refine ⟨B.single A u,?_,?_⟩
        · rw [sf.units A]; exact List.mem_map_of_mem hu
        · change B.s.xy A.s u.1 = _; rw [q,xy_back B fo.site])).1 g
      have := (occ_go hA hB oc).2
      rwa [et,sf.act_back A] at this
    · intro oc
      obtain ⟨sf,oc₁⟩ := occ_go hB hA oc
      have ya : At (B.act A a) (tp d (at' d X x)) := by
        obtain ⟨u,hu,q⟩ := ha
        refine ⟨B.single A u,?_,?_⟩
        · rw [sf.units A]; exact List.mem_map_of_mem hu
        · change B.s.xy A.s u.1 = _; rw [q,xy_back B fo.site]
      have m := (H₂ _ ya).2 oc₁
      have := (clip_send B ω.2 fo (point_in bd₁).1 (point_in bd₁).2 _ ya m).2
      have q : A.tick B (t,B.act A a) = (t',a) := Prod.ext et (sf.act_back A)
      rwa [q] at this

lemma read_go {S : Finset (RC d J)} (hS : hul S = PA.img d J X) {ω : HB d J} {ω' : HB e K}
    (H : Shw (Sc d J X) (hs d J X h) ω) (H' : Shw (Sc e K X) (hs e K X h) ω') :
    A.Read B S ω.1 ω'.1 := by
  intro x₀ t t₀ t₁ m
  have m := SY.hul_cell m
  rw [hS] at m
  obtain ⟨z,hz,q⟩ := Finset.mem_image.1 m
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.1 hz
  have c := (spot hA hx).2.2
  have rg := c.wide.range
  have f₁ : ⌊t⌋ < (J:ℤ) := Int.floor_lt.2 (by exact_mod_cast t₁)
  have fl : i+sT J X = ⌊t⌋ := SY.tj_inj (congrArg Prod.snd q) (by omega) (by omega) (Int.floor_nonneg.2 t₀.le) f₁
  have ht : t ∈ cellTime (i+sT J X) := by rw [fl]; exact ⟨Int.floor_le t,Int.lt_floor_add_one t⟩
  have ex : tp d (at' d X x) = x₀ := congrArg Prod.fst q
  subst ex
  have lg := lag hA hB
  have ht' : t+(A.t.off B.t:ℝ) ∈ cellTime (i+sT K X) := by
    have a : ((i+sT J X:ℤ):ℝ) ≤ t := ht.1
    have b : t < ((i+sT J X:ℤ):ℝ)+1 := ht.2
    push_cast at a b
    constructor <;> push_cast <;> linarith
  have mz' : (at' e X x,i+sT K X) ∈ Sc e K X := Finset.mem_image_of_mem _ hx
  obtain ⟨H₁,H₂⟩ := H _ hz t ht
  obtain ⟨H₁',H₂'⟩ := H' _ mz' _ ht'
  have pl := place hA hB hx
  constructor
  · rw [pl]
    exact H₁.trans ((word_go hA hB ⟨i,hx⟩).trans H₁'.symm)
  · intro a ha ma
    obtain ⟨sf,oc⟩ := occ_go hA hB ((H₂ a ha).1 ma)
    refine ⟨sf,(H₂' _ ?_).2 oc⟩
    obtain ⟨u,hu,q⟩ := ha
    refine ⟨A.single B u,?_,?_⟩
    · rw [sf.units B]; exact List.mem_map_of_mem hu
    · change A.s.xy B.s u.1 = _; rw [q,← pl]

lemma mark_go (Y : Finset (RC d J)) (mk : FHG.Marks) :
    A.Marked B Y (mrX d J (Sc d J X) (mkS (sA d X) (sT J X) mk))
      (mrX e K (Sc e K X) (mkS (sA e X) (sT K X) mk)) := by
  classical
  intro z hz _
  unfold mrX at hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
  obtain ⟨hp,m⟩ := List.mem_filter.1 hp
  have m := of_decide_eq_true m
  obtain ⟨⟨x,t⟩,hq,rfl⟩ := List.mem_map.1 hp
  dsimp only at m
  have mz := m
  rw [Int.floor_add_intCast] at m
  have m := mem_shift.1 m
  obtain ⟨_,_,_,_,bd⟩ := visible hA mz ⟨Int.floor_le (t+(sT J X:ℝ)),Int.lt_floor_add_one _⟩
  refine ⟨.ed (cellR (tp e (at' e X x),t+(sT K X:ℝ))) (0,tp e (at' e X x),0) false,?_,?_⟩
  · unfold mrX
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨(at' e X x,t+(sT K X:ℝ)),List.mem_filter.2
      ⟨List.mem_map.2 ⟨(x,t),hq,rfl⟩,decide_eq_true ?_⟩,rfl⟩)
    rw [Int.floor_add_intCast]; exact mem_shift.2 m
  · refine Prod.ext ?_ rfl
    change cellR _ = (A.gate B).phi (cellR (tp d (at' d X x),t+(sT J X:ℝ)))
    rw [point_map B _ bd,place hA hB m,add_assoc,lag hA hB]

theorem shown {S : Finset (RC d J)} (hS : hul S = PA.img d J X) {ω : HB d J} {ω' : HB e K}
    (H : Shw (Sc d J X) (hs d J X h) ω) (H' : Shw (Sc e K X) (hs e K X h) ω') (mk : FHG.Marks) :
    A.HR B S (ω,mrX d J (Sc d J X) (mkS (sA d X) (sT J X) mk))
      (ω',mrX e K (Sc e K X) (mkS (sA e X) (sT K X) mk)) := by
  have s := hA.contain hS
  exact ⟨⟨s,read_go hA hB hS H H',read_go hB hA ((hA.hul_iff hB s).1 hS) H' H⟩,
    mark_go hA hB _ mk,mark_go hB hA _ mk⟩
end
end Tile
#print axioms Tile.shown
#print axioms Tile.exists_go
end FH.CT
