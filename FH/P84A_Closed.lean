/-
Equivalence of the diagonal open run and the actual periodic run. Both carry the same occupancy.
-/
import FH.P84A_Lift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

open FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {x : Site}

theorem nice_word {h : History} (q : Nice h) (t : ℝ) (x : Site) :
    some (wordAt h.w h.acts t x) =
      chain ((TV h.acts x).filter (fun u => decide (u.1 ≤ t))) (h.w x) := by
  have s (x : Site) := TV_chron (q.one x) (q.dst x) (q.srt x)
  have c := wordAt_site q.one q.dst (fun x => by rw [s]; exact q.rn x) t x
  rwa [s] at c

theorem nice_base (hd : 2 ≤ d) (hs : StrictMono ts)
    (r : run (bT d ts ev) w = some w) : Nice ⟨w,bT d ts ev⟩ := by
  refine ⟨fun x => ?_,fun x => ?_,fun x => srt_bT hd hs _,fun x => ⟨w x,(run_iff _ _ _).mp r x⟩⟩
  · have u := acts_one hd (lst ts ev) x
    rwa [acts_lst] at u
  · exact List.pairwise_ofFn.2 fun i j h _ _ => (hs h).ne

theorem same_chain (hd : 0 < d) (i : PA.KT d) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    run (bT d ts ev) (canonicalWord i) = some (canonicalWord i) ↔
      ∀ x, chain (TV (bT d ts ev) x) (perW i x) = some (perW i x) := by
  rw [run_iff]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ sites d
  · rw [canonical_on i hx]
  · have e : redT d x ≠ x := fun g => hx (g ▸ PA.redT_dom hd x)
    rw [TV_off e]
    simp [chain]

theorem closed_iff (hd : 0 < d) (hs : StrictMono ts) (u : ℕ) (i : PA.KT d)
    (ev : Fin n → FreeEvent) :
    (∃ w, run (FH.P.TH d u (perW i) ts ev).acts (perW i) = some w ∧
      ∀ x ∈ sites d, w x = perW i x) ↔
    run (bT d ts ev) (canonicalWord i) = some (canonicalWord i) := by
  rw [acts_bT _ hs,same_chain hd]
  exact run_bT hd

theorem closed_legal (hd : 0 < d) (hs : ts ∈ Sx 0 u n) (i : PA.KT d)
    (ev : Fin n → FreeEvent) :
    Dt d u (perW i) ts ev ↔
      legal d (lst ts ev) ∧ run (acts d (lst ts ev)) (canonicalWord i) = some (canonicalWord i) := by
  rw [acts_lst,legal_lst,same_chain hd]
  exact ⟨fun h => ⟨h.ok,h.run⟩,fun h => ⟨hs.1,hs.2,h.1,perW_red i,h.2⟩⟩

theorem nice_canonical (hd : 2 ≤ d) (D : Dt d u (perW i) ts ev) :
    Nice ⟨canonicalWord i,bT d ts ev⟩ :=
  nice_base hd D.mono ((same_chain (by omega) i ts ev).mpr D.run)

theorem periodic_occ (hd : 2 ≤ d) (D : Dt d u (perW i) ts ev) :
    (FH.P.TH d u (perW i) ts ev).occ = occ d 0 u (canonicalWord i) (bT d ts ev) := by
  have h := nice_base hd D.mono ((run_iff _ _ _).2 D.run)
  have k := nice_canonical hd D
  unfold THist.occ occ
  rw [acts_bT _ D.mono,Int.cast_zero,Int.cast_natCast]
  congr 1
  funext t
  congr 1
  unfold count
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have e := nice_word k t x
  change some (wordAt (canonicalWord i) (bT d ts ev) t x) =
    chain ((TV (bT d ts ev) x).filter _) (canonicalWord i x) at e
  rw [canonical_on i hx] at e
  exact congrArg Letter.n (Option.some.inj ((nice_word h t x).trans e.symm))

theorem lift_word (hd : 2 ≤ d) (D : Dt d u (perW i) ts ev) (hx : winS d x)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t < u) :
    wordAt (perW i) (liftH d u (perW i) (b0 ts ev)).acts t x =
      wordAt (canonicalWord i) (bT d ts ev) t (redT d x) := by
  have a := nice_word (nice_lift hd D) t x
  have b := nice_word (nice_canonical hd D) t (redT d x)
  have e : chain (prior u (TV (bT d ts ev) (redT d x))) (perW i x) = some (perW i x) := by
    rw [← D.per x]
    exact chain_rep (D.run _) _
  rw [show (liftH d u (perW i) (b0 ts ev)).w = perW i from rfl,
    central_prefix hd D hx h0 h1,chain_append,e,Option.bind_some] at a
  change some (wordAt (canonicalWord i) (bT d ts ev) t (redT d x)) =
    chain ((TV (bT d ts ev) (redT d x)).filter _) (canonicalWord i (redT d x)) at b
  rw [canonical_on i (PA.redT_dom (by omega) _),D.per] at b
  exact Option.some.inj (a.trans b.symm)

#print axioms same_chain
#print axioms closed_iff
#print axioms closed_legal
#print axioms nice_canonical
#print axioms periodic_occ
#print axioms lift_word
end FH.P84A
