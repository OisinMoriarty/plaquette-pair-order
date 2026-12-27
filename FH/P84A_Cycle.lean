/-
Exact cyclic cut of one local list, permitting the value zero and an event at the lower face.
-/
import FH.P84A_Frame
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
variable {Z : List En} {init f : Letter} {v : En}

def beforeEn (b : ℝ) (Z : List En) := Z.filter fun q => decide (q.1 ≤ b)
def afterEn (b : ℝ) (Z : List En) := Z.filter fun q => decide (b < q.1)
def shiftEn (J : ℕ) (a : ℝ) (v : En) : En := (cycleTime J a v.1,v.2)
def spin (J : ℕ) (a : ℝ) (Z : List En) :=
  (afterEn (reduceTime J a) Z ++ beforeEn (reduceTime J a) Z).map (shiftEn J a)

theorem cut_en (s : R4.Srt Z) (b : ℝ) : Z = beforeEn b Z ++ afterEn b Z :=
  split_at Prod.fst (s.imp fun h => h.le) b

theorem mem_spin (J : ℕ) (a : ℝ) :
    v ∈ spin J a Z ↔ ∃ q ∈ Z, shiftEn J a q = v := by
  rw [spin,List.mem_map]
  refine exists_congr fun q => and_congr_left fun _ => ?_
  rw [List.mem_append,afterEn,beforeEn,List.mem_filter,List.mem_filter,← and_or_left]
  simp [lt_or_ge]

theorem spin_srt (r : ∀ q ∈ Z, 0 ≤ q.1 ∧ q.1 < J) (s : R4.Srt Z) (a : ℝ) :
    R4.Srt (spin J a Z) := by
  unfold spin R4.Srt
  rw [List.pairwise_map,List.pairwise_append]
  refine ⟨(s.filter _).imp_of_mem (fun {u v} hu hv init => ?_),
    (s.filter _).imp_of_mem (fun {u v} hu hv init => ?_),fun u hu v hv => ?_⟩
  · have c := of_decide_eq_true (List.mem_filter.mp hu).2
    have d := of_decide_eq_true (List.mem_filter.mp hv).2
    simp only [shiftEn,cycleTime,rr,if_pos c,if_pos d,add_lt_add_iff_right,init]
  · have c := of_decide_eq_true (List.mem_filter.mp hu).2
    have d := of_decide_eq_true (List.mem_filter.mp hv).2
    simp only [shiftEn,cycleTime,rr,if_neg (not_lt.mpr c),if_neg (not_lt.mpr d),
      add_lt_add_iff_right,init]
  · obtain ⟨m,n⟩ := List.mem_filter.mp hu
    obtain ⟨p,q⟩ := List.mem_filter.mp hv
    simp only [shiftEn,cycleTime,rr,if_pos (of_decide_eq_true n),
      if_neg (not_lt.mpr (of_decide_eq_true q))]
    linarith [(r u m).2,(r v p).1]

structure Anchored (Z : List En) (b : ℝ) (init f : Letter) : Prop where
  loop : chain Z init = some init
  start : chain (beforeEn b Z) init = some f

theorem Anchored.stop (g : Anchored Z b init f) (s : R4.Srt Z) :
    chain (afterEn b Z) f = some init := by
  have h := g.loop
  rwa [cut_en s b,chain_append,g.start,Option.bind_some] at h

theorem Anchored.run (g : Anchored Z (reduceTime J a) init f) (s : R4.Srt Z) :
    chain (spin J a Z) f = some f := by
  rw [spin,chain_map (f:=shiftEn J a) (fun _ => rfl),chain_append,g.stop s,Option.bind_some,g.start]

theorem Anchored.unique {init' : Letter} (g : Anchored Z b init f) (k : Anchored Z b init' f)
    (s : R4.Srt Z) : init = init' :=
  Option.some.inj ((g.stop s).symm.trans (k.stop s))

theorem spin_restore (s : R4.Srt Z) (k : chain (spin J a Z) f = some f) :
    ∃ init, Anchored Z (reduceTime J a) init f := by
  rw [spin,chain_map (f:=shiftEn J a) (fun _ => rfl),chain_append] at k
  cases p : chain (afterEn (reduceTime J a) Z) f with
  | none => rw [p] at k; contradiction
  | some init =>
    rw [p,Option.bind_some] at k
    refine ⟨init,?_,k⟩
    rw [cut_en s (reduceTime J a),chain_append,k,Option.bind_some,p]

#print axioms mem_spin
#print axioms spin_srt
#print axioms Anchored.run
#print axioms Anchored.unique
#print axioms spin_restore
end FH.P84A
