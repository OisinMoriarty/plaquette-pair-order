/-
Sort the selected labels into seam labels and interior prescribed labels. Merge them back with the complementary labels on the full-measure tie-free set.
-/
import FH.DT_Class
import FH.DT_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

theorem pick (hm : 2 ≤ m) (w : Word) (h : ts ∈ Sx 0 m n) (p : ∀ i, Mv m (ev i)) :
    ∃ (L : List Ev) (k : ℕ) (s : Fin k → ℝ) (f : Fin k → FreeEvent),
      (lst ts ev).Perm (L ++ lst s f) ∧
      Unrestr (FHG.tbox m m) (recT m w L) ∧ (∀ y ∈ L, Wr m y.2) ∧
      (∀ y ∈ lst s f, ¬ Wr m y.2) ∧ StrictMono s ∧
      (∀ i, Interior (FHG.tbox m m) (s i) (f i)) ∧ k ≤ n := by
  let q := fun y : Ev => decide (Wr m y.2)
  let r := fun y => !(q y)
  have a : ∀ y ∈ lst ts ev, Mv m y.2 ∧ 0 < y.1 ∧ y.1 < m :=
    lst_forall.2 fun i => ⟨p i,h.2 i⟩
  have d := srt_ofFn ev h.1
  obtain ⟨k,s,f,u,v⟩ := srt_get ((lst ts ev).filter r) (d.filter r)
  change _ = lst s f at v
  have E : (lst ts ev).Perm ((lst ts ev).filter q ++ lst s f) := by
    rw [← v]
    exact (List.filter_append_perm q _).symm
  have l : ∀ y ∈ (lst ts ev).filter q, FHG.okT m y.2 ∧ Wr m y.2 ∧ 0 < y.1 ∧ y.1 < m := by
    intro y hy
    obtain ⟨hl,hq⟩ := List.mem_filter.1 hy
    exact ⟨(a y hl).1.okT,of_decide_eq_true hq,(a y hl).2⟩
  have g : ∀ y ∈ lst s f, Mv m y.2 ∧ ¬ Wr m y.2 ∧ 0 < y.1 ∧ y.1 < m := by
    rw [← v]
    intro y hy
    obtain ⟨hl,hq⟩ := List.mem_filter.1 hy
    exact ⟨(a y hl).1,by simpa [r,q] using hq,(a y hl).2⟩
  refine ⟨_,k,s,f,E,recT_unr hm w l,fun y hy => (l _ hy).2.1,fun y hy => (g _ hy).2.1,u,?_,?_⟩
  · intro i
    obtain ⟨mv,hn,ht,ht'⟩ := (lst_forall.1 g) i
    exact interior_of (by omega) ht ht' mv hn
  · have e := E.length_eq
    simp only [lst,List.length_ofFn,List.length_append] at e
    omega


theorem merge_srt {k : ℕ} {s : Fin k → ℝ} {f : Fin k → FreeEvent}
    (hs : s ∈ Sx 0 m k) (ht : ts ∈ Sx 0 m n) (hS : ∀ i, ts i ∉ Set.range s) :
    ∃ (N : ℕ) (u : Fin N → ℝ) (e : Fin N → FreeEvent), u ∈ Sx 0 m N ∧
      ms u e = ms s f + ms ts ev ∧ (lst s f ++ lst ts ev).Perm (lst u e) := by
  have nd : ((ms s f + ms ts ev).map Prod.fst).Nodup := by
    rw [Multiset.map_add]
    have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ),
        r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
      unfold ms at hr; rw [Multiset.map_map] at hr
      obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
    refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.1.injective,ms_nodup.2 ht.1.injective,
      Multiset.disjoint_left.2 fun {r} h3 h4 => ?_⟩
    obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
    exact hS j ⟨i,hj.symm⟩
  obtain ⟨N,u,e,mo,h⟩ := srt_ex nd
  refine ⟨N,u,e,⟨mo,?_⟩,h,?_⟩
  · refine (ms_forall (p := fun t (_ : FreeEvent) => 0 < t ∧ t < (m:ℝ)) (ev := e)).1 ?_
    rw [h]; intro z hz
    rcases Multiset.mem_add.1 hz with h|h
    · exact (ms_forall (p := fun t _ => 0 < t ∧ t < (m:ℝ))).2 hs.2 z h
    · exact (ms_forall (p := fun t _ => 0 < t ∧ t < (m:ℝ))).2 ht.2 z h
  · rw [← Multiset.coe_eq_coe,← Multiset.coe_add,← ms_list,← ms_list,← ms_list,h]

def W (Φp : State → ℕ → MPot) (S : State) (m : ℕ) (w : Word) (n : ℕ)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : ℝ≥0∞ := wT S.P (tor Φp S) m 0 w ev ts

theorem W_mm (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (w : Word) :
    MM (FH.HX.Sh.up (W Φp S m w)) :=
  up_meas _ fun n ev => wT_meas (tor_meas pf.toPotOkM) 0 w ev

theorem W_good (hd : b₀ ∣ m) (hm : 0 < m) (h : ts ∈ Sx 0 m n)
    (u : W Φp S m w n ts ev ≠ 0) :
    (∀ i, Mv m (ev i)) ∧ Dt m m (wp m w) ts ev := by
  unfold W wT at u
  rw [cube_sites hd hm] at u
  have p : (∀ i, Mv m (ev i)) ∧ run ((tH w ts ev).timed m) w = some w := by
    by_contra t; exact u (if_neg t)
  obtain ⟨mv,r⟩ := p
  rw [timed_bT h.1 mv] at r
  exact ⟨mv,dt_of hm h.1 h.2 mv r⟩
end Charge
end FH.DT
#print axioms FH.DT.Charge.pick
#print axioms FH.DT.Charge.merge_srt
#print axioms FH.DT.Charge.W_good
