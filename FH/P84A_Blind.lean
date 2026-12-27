/-
No translated copy of an interior event contributes a half-action at the cut or at a remote trial.
-/
import FH.P84A_Nested
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskF

open FH.DT
variable {y z : Ev}

def BlindT (d J : ℕ) (V R : Box) :=
  ∀ y : Ev, inP V y.1 y.2 → ∀ z ∈ tile d J (reduceEv d J y), ¬ Kc R z.1 z.2

theorem red_displaced (d : ℕ) (x : Site) (o : Offset) :
    redT d (displaced d o x) = redT d x := by simp [displaced,redT]

theorem tile_reads (p : Place d J V) (h : inP V y.1 y.2) (hz : z ∈ tile d J (reduceEv d J y)) :
    readTime J V z.1 = y.1 ∧ ∀ u ∈ z.2.units, readSite d V u.x ∈ V.sites := by
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp hz
  constructor
  · change cycleTime J V.t0 (reduceTime J (reduceTime J y.1 + o.2.2 * J)) = y.1
    rw [reduceTime_add p.hJ,reduceTime_id (reduceTime_rng p.hJ _),p.time h.2]
  have fix (x : Site) (hx : x ∈ V.sites) (z : Site) (e : redT d z = redT d x) :
      readSite d V z ∈ V.sites := by
    have k : readSite d V z = x :=
      (lf_eq (p:=corner V) (z:=z) (x:=x) p.pos (p.sub.1 hx)).mpr e
    rwa [k]
  obtain ⟨t,w⟩ := y
  cases w with
  | pin x a b =>
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact fix x (h.1 ⟨x,a,b⟩ List.mem_cons_self) _ ((red_displaced _ _ _).trans (red_red x))
  | move x o' a b a' b' =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|r
    · exact fix x (h.1 ⟨x,a,a'⟩ List.mem_cons_self) _ ((red_displaced _ _ _).trans (red_red x))
    · rw [List.mem_singleton.mp r]
      exact fix (nbr x o') (h.1 ⟨nbr x o',b,b'⟩ (by simp [FreeEvent.units])) _
        (red_nbr ((red_displaced _ _ _).trans (red_red x)) o')

theorem tile_move (p : Place d J V) (h : inP V y.1 y.2) (hz : z ∈ tile d J (reduceEv d J y))
    {o a b a' b'} (e : z.2 = .move x o a b a' b') :
    readSite d V x ∈ V.sites ∧ readSite d V (nbr x o) ∈ V.sites := by
  have g := (tile_reads p h hz).2
  rw [e] at g
  exact ⟨g ⟨x,a,a'⟩ List.mem_cons_self,g ⟨nbr x o,b,b'⟩ (by simp [FreeEvent.units])⟩

theorem blind_of_remote (p : Place d J V) (r : ∀ x ∈ R.sites, ∀ t,
    R.t0 < t → t < R.t1 → remote d J V x t) : BlindT d J V R := by
  intro y h z hz e
  obtain ⟨t,x,o,a,b,a',b',m,n⟩ := e.cross
  obtain ⟨i,j⟩ := tile_move p h hz m
  have q : V.t0 < readTime J V z.1 ∧ readTime J V z.1 < V.t1 := by
    rw [(tile_reads p h hz).1]
    exact h.2
  by_cases k : x ∈ R.sites
  · exact r _ k _ t.1 t.2 ⟨i,q⟩
  have w : nbr x o ∈ R.sites := by by_contra a; exact n (iff_of_false k a)
  exact r _ w _ t.1 t.2 ⟨j,q⟩

theorem Place.nb (p : Place d J V) (o : Bool) (r : readSite d V x ∈ V.sites) :
    readSite d V (nbr x o) = nbr (readSite d V x) o := by
  refine nb_lf p.pos ?_
  change nbr (readSite d V x) o ∈ bxS d (corner V)
  rw [mem_bxS]
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at r
  have l := p.l1
  have k := p.l2
  cases o <;> simp only [nbr,corner,if_true,Bool.false_eq_true,if_false] <;> omega

theorem blind_at_cut (p : Place d J V) : BlindT d J V V := by
  intro y h z hz e
  obtain ⟨_,x,o,a,b,a',b',m,n⟩ := e.cross
  obtain ⟨i,j⟩ := tile_move p h hz m
  rw [p.nb o i] at j
  refine n ⟨fun k => by rwa [p.read_fixes k] at j,fun k => ?_⟩
  have u := (p.nb o i).symm.trans (p.read_fixes k)
  have r : readSite d V x = x := by
    cases o <;> simp [nbr,Prod.ext_iff] at u <;> exact Prod.ext u.1 u.2
  rwa [r] at i

theorem MixT.blind (m : MixT d J V L I ℓ) (b : BlindT d J V R) :
    (halvesT d J R ℓ).Perm (halvesT d J R L) := by
  have e : hv R ((I.map (reduceEv d J)).flatMap (tile d J)) = [] := by
    apply hv_nil
    intro z hz
    obtain ⟨v,hv,k⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact b y (m.kept _ hy) _ k
  refine (m.tile_perm.flatMap_right (hv1 R)).trans ?_
  change (hv R (_ ++ _)).Perm _
  rw [hv_app,e,List.append_nil]
  exact List.Perm.refl _

#print axioms red_displaced
#print axioms tile_reads
#print axioms tile_move
#print axioms blind_of_remote
#print axioms Place.nb
#print axioms blind_at_cut
#print axioms MixT.blind
end FH.P84A
