/-
Reading a word and an action at any point of the finite lift via the opened period.
-/
import FH.P84A_PeriodicWords
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

open FH.DT
variable {i i' j : PA.KT d}

variable {v : En} {w : Word} {X : Finset Cell}

def covered (J : ℕ) (t : ℝ) := -2*(J:ℝ) ≤ t ∧ t < 3*J

def readTime (J : ℕ) (V : Box) (t : ℝ) := cycleTime J V.t0 (reduceTime J t)

def readSite (d : ℕ) (V : Box) (x : Site) := lf d (corner V) x

theorem Place.covered (p : Place d J V) (h : V.t0 ≤ t ∧ t ≤ V.t1) : covered J t := by
  constructor <;> linarith [p.lo,p.hi]

theorem Place.read_site (p : Place d J V) (x : Site) : readSite d V x ∈ p.frame.sites :=
  lf_mem (p:=corner V) p.pos _

theorem Place.read_fixes (p : Place d J V) (hx : x ∈ V.sites) :
    readSite d V x = x :=
  (lf_eq (p:=corner V) (z:=x) (x:=x) p.pos (p.sub.1 hx)).mpr rfl

theorem Place.read_time (p : Place d J V) (t : ℝ) :
    V.t0 < readTime J V t ∧ readTime J V t ≤ V.t0+J :=
  cycleTime_fits p.hJ _ (reduceTime_rng p.hJ _)

theorem read_red (hJ : 0 < J) (V : Box) (t : ℝ) :
    reduceTime J (readTime J V t) = reduceTime J t := by
  rw [readTime,cycleTime_reduce hJ,reduceTime_id (reduceTime_rng hJ _)]

theorem Regular.period_entry (g : Regular d J T) (hd : 0 < d) (hJ : 0 < J)
    (hx : winS d x) (ht : covered J v.1) :
    v ∈ TV (chron (copies d J T)) x ↔
      (reduceTime J v.1,v.2) ∈ TV (primary d T) (redT d x) := by
  rw [g.mem_lift hd,and_iff_right hx]
  constructor
  · rintro ⟨k,_,q,hq,rfl⟩
    simp only [shE,reduceTime_add hJ,reduceTime_id (g.times hq)]
    exact hq
  · intro l
    exact ⟨⌊v.1/J⌋,floor_in_periods hJ ht,_,l,Prod.ext (epoch_eq J v.1).symm rfl⟩

theorem Regular.read_entry (g : Regular d J T) (p : Place d J V)
    (hx : winS d x) (ht : covered J v.1) (w : Word) :
    v ∈ TV (liftH d J w T).acts x ↔
      (readTime J V v.1,v.2) ∈ TV (opening d J V T) (readSite d V x) := by
  rw [lift_acts,g.period_entry p.pos p.hJ hx ht,p.list g (p.read_site x),
    readSite,red_lf p.pos,mem_spin]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨q,hq,e⟩
    have b : cycleTime J V.t0 q.1 = cycleTime J V.t0 (reduceTime J v.1) := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    have eq : q = (reduceTime J v.1,v.2) := Prod.ext
      (cycleTime_inj p.hJ _ (g.times hq) (reduceTime_rng p.hJ v.1) b) y
    rwa [← eq]

theorem Indexed.read_word (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T)
    (hx : winS d x) (ht : covered J t) :
    wordAt (perW i) (liftH d J (perW i) T).acts t x =
      wordAt (perW j) (opening d J V T) (readTime J V t) (readSite d V x) := by
  have k := p.read_time t
  rw [g.word_lift p.pos p.hJ h.closed hx ht,h.current p g (p.read_site x) ⟨k.1.le,k.2⟩,
    readSite,red_lf p.pos,read_red p.hJ]

theorem agree_reads {Y Z : History} (h : Nice Y) (k : Nice Z)
    (words : ∀ z ∈ X, ∀ t ∈ cellTime z.2, wordAt Y.w Y.acts t z.1 = wordAt Z.w Z.acts t z.1)
    (lists : ∀ z ∈ X, ∀ q : En, q.1 ∈ cellTime z.2 → (q ∈ TV Y.acts z.1 ↔ q ∈ TV Z.acts z.1)) :
    AgreeOn X Y Z := by
  intro z hz
  refine ⟨words z hz,?_⟩
  have eq : (TV Y.acts z.1).filter (fun q => decide (q.1 ∈ cellTime z.2)) =
      (TV Z.acts z.1).filter (fun q => decide (q.1 ∈ cellTime z.2)) := by
    refine R4.Srt.eq ((h.srt _).filter _) ((k.srt _).filter _) (fun q => ?_)
    rw [List.mem_filter,List.mem_filter]
    exact and_congr_left (fun p => lists z hz q (of_decide_eq_true p))
  have a := list_TV (h.one z.1) (cellTime z.2)
  have b := list_TV (k.one z.1) (cellTime z.2)
  rw [eq] at a
  refine Eq.trans ?_ ((a.trans b.symm).trans ?_) <;> congr!

theorem Indexed.read_inner (h : Indexed d J V T i j) (p : Place d J V)
    (g : Regular d J T) (s : Str V X) :
    AgreeOn X (liftH d J (perW i) T) ⟨perW j,opening d J V T⟩ := by
  have n : Nice ⟨perW j,opening d J V T⟩ := (g.opened p).nice (h.forward p g)
  refine agree_reads (g.nice_cover p.pos p.hJ h.closed) n (fun z hz t ht => ?_) ?_
  · have e := (s z hz).2 t ht
    exact h.lifted p g (s z hz).1 ⟨e.1.le,e.2.le⟩
  intro z hz q hq
  have e := (s z hz).2 q.1 hq
  have r := g.read_entry p (p.win (s z hz).1) (p.covered ⟨e.1.le,e.2.le⟩) (perW i) (v:=q)
  rw [p.read_fixes (s z hz).1,readTime,p.time e,Prod.mk.eta] at r
  exact r

#print axioms read_red
#print axioms Regular.period_entry
#print axioms Regular.read_entry
#print axioms Indexed.read_word
#print axioms agree_reads
#print axioms Indexed.read_inner
end FH.P84A
