/-
Exterior observations in the five-period lift, transported through the chosen fundamental cut.
-/
import FH.P84A_Reading
import FH.RF_Local
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}


open FH.DT
variable {i i' j : PA.KT d}
open FH.RiskF

variable {X : Finset Cell}

/-- A point not in any translated copy of the interior. -/
def remote (d J : ℕ) (V : Box) (x : Site) (t : ℝ) :=
  ¬ inside V (readSite d V x) (readTime J V t)

theorem remote_of_shifts (p : Place d J V)
    (h : ∀ a b k : ℤ, ¬ inside V (x.1+a*d,x.2+b*d) (t+k*J)) :
    remote d J V x t := by
  have q : redT d x = redT d (readSite d V x) :=
    (red_lf (p:=corner V) p.pos x).symm
  obtain ⟨a,ha⟩ : (d:ℤ) ∣ (readSite d V x).1-x.1 := Int.ModEq.dvd (congrArg Prod.fst q)
  obtain ⟨b,hb⟩ : (d:ℤ) ∣ (readSite d V x).2-x.2 := Int.ModEq.dvd (congrArg Prod.snd q)
  obtain ⟨k,hk⟩ := (reduceTime_iff p.hJ).mp (read_red p.hJ V t)
  have e : readSite d V x = (x.1+a*d,x.2+b*d) := Prod.ext (by linarith) (by linarith)
  unfold remote
  rw [e,hk]
  exact h a b k

theorem sky_entries (T : List Timed) (x : Site) (v : En) :
    v ∈ TV T x ↔ v ∈ (sky T x v.1).flatMap unf := by
  rw [TV_alx,sky,List.mem_flatMap,List.mem_flatMap]
  refine exists_congr fun q => ?_
  rw [List.mem_filter,and_assoc]
  constructor
  · rintro ⟨m,k⟩
    refine ⟨m,?_,k⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp k
    exact decide_eq_true rfl
  · exact fun h => ⟨h.1,h.2.2⟩

theorem Indexed.driven (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T) :
    Driven p.frame (opening d J V T) (perW j) (perW j) :=
  ⟨_,h.forward p g,fun _ _ => rfl⟩

section
variable (p : Place d J V) (g : Regular d J T) (f : Regular d J U)
  (h : Indexed d J V T i j) (k : Indexed d J V U i' j)
  (m : Mirror V (opening d J V T) (opening d J V U))
include p g f h k m

theorem outer_word (hx : winS d x) (ht : covered J t) (r : remote d J V x t) :
    wordAt (perW i) (liftH d J (perW i) T).acts t x =
      wordAt (perW i') (liftH d J (perW i') U).acts t x := by
  rw [h.read_word p g hx ht,k.read_word p f hx ht]
  exact m.word (chron_so _) (chron_so _) (h.driven p g) (k.driven p f) p.sub.1 _ _ r

theorem outer_agree (onX : ∀ z ∈ X, winS d z.1 ∧
    ∀ t ∈ cellTime z.2, covered J t ∧ remote d J V z.1 t) :
    AgreeOn X (liftH d J (perW i) T) (liftH d J (perW i') U) := by
  refine agree_reads (g.nice_cover p.pos p.hJ h.closed) (f.nice_cover p.pos p.hJ k.closed)
    (fun z hz t ht => ?_) ?_
  · obtain ⟨a,b⟩ := (onX z hz).2 t ht
    exact outer_word p g f h k m (onX z hz).1 a b
  intro z hz v hv
  obtain ⟨a,b⟩ := (onX z hz).2 v.1 hv
  rw [g.read_entry p (onX z hz).1 a,f.read_entry p (onX z hz).1 a,sky_entries,sky_entries]
  exact Iff.of_eq (congrArg (fun l => (readTime J V v.1,v.2) ∈ l.flatMap unf)
    (m _ _ b))

end

#print axioms remote_of_shifts
#print axioms sky_entries
#print axioms Indexed.driven
#print axioms outer_word
#print axioms outer_agree
end FH.P84A
