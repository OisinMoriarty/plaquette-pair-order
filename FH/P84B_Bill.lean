/-
Every torus list splits at a box. The local clock bill is at most the bill of
the torus list, once the local clocks and the seam are read in three periods.
-/
import FH.P84B_Seat
import FH.BP_Often
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.HX.Sh hiding tmE
open FH.P84A
open FH.HX.Ex FH.BP
variable {d J n : ℕ} {V : Box} {L I ℓ : List Ev} {q : ℝ} {S S' : List ℝ}

theorem mix_exists (V : Box) (o : Srt ℓ) : ∃ L I, MixT d J V L I ℓ := by
  let c (y : Ev) : Prop := InCut d J V y.1 y.2
  let pick (y : Ev) : Ev := if h : c y then h.choose else y
  have good (y : Ev) (h : c y) : inP V (pick y).1 (pick y).2 ∧ reduceEv d J (pick y) = y := by
    have e : pick y = h.choose := dif_pos h
    rw [e]; exact h.choose_spec
  let A := (ℓ.filter fun y => decide (c y)).map pick
  let I := A.mergeSort fun a b => decide (a.1 ≤ b.1)
  have per : I.Perm A := List.mergeSort_perm _ _
  have back : A.map (reduceEv d J) = ℓ.filter fun y => decide (c y) := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (ℓ.filter fun y => decide (c y))]
    exact List.map_congr_left fun y hy => (good y (of_decide_eq_true (List.mem_filter.mp hy).2)).2
  have dist : I.Pairwise fun a b => a.1 ≠ b.1 := by
    refine per.symm.pairwise ?_ fun h => h.symm
    refine List.pairwise_map.mpr ((List.Pairwise.filter _ o).imp_of_mem fun {a b} ha hb h e => ?_)
    have x := congrArg Prod.fst (good a (of_decide_eq_true (List.mem_filter.mp ha).2)).2
    have y := congrArg Prod.fst (good b (of_decide_eq_true (List.mem_filter.mp hb).2)).2
    simp only [reduceEv] at x y
    exact h.ne (x.symm.trans ((congrArg (reduceTime J) e).trans y))
  have sorted : I.Pairwise fun a b => a.1 ≤ b.1 := by
    have h := List.sorted_mergeSort (le := fun a b : Ev => decide (a.1 ≤ b.1))
      (fun a b c x y => decide_eq_true ((of_decide_eq_true x).trans (of_decide_eq_true y)))
      (fun a b => by simpa using le_total a.1 b.1) A
    exact h.imp fun h => of_decide_eq_true h
  refine ⟨ℓ.filter fun y => decide (¬ c y),I,o,?_,?_,?_,?_⟩
  · exact (sorted.and dist).imp fun h => lt_of_le_of_ne h.1 h.2
  · exact fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (per.mem_iff.mp hy)
    exact (good z (of_decide_eq_true (List.mem_filter.mp hz).2)).1
  · refine List.Perm.trans ?_ (((per.map _).trans (List.Perm.of_eq back)).symm.append_left _)
    have t := List.filter_append_perm (fun y => decide (c y)) ℓ
    refine (t.symm.trans List.perm_append_comm).trans (List.Perm.of_eq ?_)
    congr 1
    exact List.filter_congr fun y _ => by simp

def ring (J : ℕ) (V : Box) (S : List ℝ) : List ℝ :=
  List.flatMap (fun k : ℤ => (V.t0::S).map fun c => c - (k:ℝ)*J) [-1,0,1]

theorem ring_size (J : ℕ) (V : Box) (S : List ℝ) : (ring J V S).length = 3*(S.length+1) := by
  simp [ring]; ring

theorem peak_cmp {a a' x x' : ℝ} (b : logp (q/(x-a)) ≤ peak q a' x' S')
    (c : ∀ s ∈ S, ∃ s' ∈ S', |x-s| = |x'-s'|) : peak q a x S ≤ peak q a' x' S' := by
  induction S with
  | nil => exact b
  | cons s S ih =>
    obtain ⟨s',m,e⟩ := c s List.mem_cons_self
    refine max_le ?_ (ih fun z hz => c z (List.mem_cons_of_mem _ hz))
    rw [e]
    exact from_cap m _ _ _

theorem bill_cmp (p : P84A.Place d J V) (hq : 0 < q) (m : MixT d J V L I ℓ)
    {t : Fin n → ℝ} {e : Fin n → FreeEvent} (h : ℓ = lst t e) (mono : StrictMono t)
    (pos : ∀ i, 0 < t i) (S : List ℝ) :
    bill q V.t0 S (pack I).2.1 ≤ bill q 0 (ring J V S) t := by
  have J0 : (0:ℝ) < J := by exact_mod_cast p.hJ
  let s : Fin I.length → ℝ := fun j => (I.get j).1
  change bill q V.t0 S s ≤ _
  have sm : StrictMono s := fun a b h => List.pairwise_iff_get.mp m.inner_order a b h
  have rng (j) : V.t0 < s j ∧ s j < V.t1 := (m.kept _ (I.get_mem j)).2
  have ex (j) : ∃ a, t a = reduceTime J (s j) := by
    have k : reduceEv d J (I.get j) ∈ ℓ := m.perm.mem_iff.mpr
      (List.mem_append_right _ (List.mem_map_of_mem (I.get_mem j)))
    rw [h] at k
    obtain ⟨a,ha⟩ := (List.mem_ofFn' _ _).mp k
    exact ⟨a,congrArg Prod.fst ha⟩
  choose φ hφ using ex
  have inj : Function.Injective φ := by
    intro a b e
    apply sm.injective
    refine reduceTime_inj p.hJ (a:=V.t0) ⟨(rng a).1,(rng a).2.le.trans p.sub.2.2⟩
      ⟨(rng b).1,(rng b).2.le.trans p.sub.2.2⟩ ?_
    rw [← hφ,← hφ,e]
  have key (j) : peak q (prev V.t0 s j) (s j) S ≤ peak q (prev 0 t (φ j)) (t (φ j)) (ring J V S) := by
    set k := ⌊s j/J⌋ with hk
    have red : t (φ j) = s j - k*J := hφ j
    have k1 : k ∈ ([-1,0,1] : List ℤ) := by
      have a : (-1:ℤ) ≤ k := Int.le_floor.mpr (by
        rw [le_div_iff₀ J0]; push_cast; linarith [(rng j).1,p.lo])
      have b : k < 2 := Int.floor_lt.mpr (by
        rw [div_lt_iff₀ J0]; push_cast; linarith [(rng j).2,p.hi])
      simp; omega
    have shift (c : ℝ) (hc : c ∈ V.t0::S) : ∃ s' ∈ ring J V S, |s j-c| = |t (φ j)-s'| :=
      ⟨c-k*J,List.mem_flatMap.mpr ⟨k,k1,List.mem_map_of_mem hc⟩,by rw [red]; congr 1; ring⟩
    refine peak_cmp ?_ fun c hc => shift c (List.mem_cons_of_mem _ hc)
    by_cases z : j.val = 0
    · have e₀ : prev V.t0 s j = V.t0 := by unfold prev; rw [dif_pos z]
      obtain ⟨s',mem,e'⟩ := shift V.t0 List.mem_cons_self
      rw [e₀,← abs_of_pos (sub_pos.mpr (rng j).1),e']
      exact from_cap mem _ _ _
    let i : Fin I.length := ⟨j.val-1,by omega⟩
    have e₀ : prev V.t0 s j = s i := by unfold prev; rw [dif_neg z]
    have il : s i < s j := sm (show i < j by simp only [Fin.lt_def,i]; omega)
    have pr : prev 0 t (φ j) < t (φ j) ∧ 0 ≤ prev 0 t (φ j) := by
      unfold prev
      split
      · exact ⟨pos _,le_rfl⟩
      · exact ⟨mono (by simp only [Fin.lt_def]; omega),(pos _).le⟩
    rw [e₀]
    refine le_trans ?_ (incoming _ _ _ _)
    refine gap_cmp hq le_rfl (sub_pos.mpr pr.1) ?_
    have fl : ⌊s i/J⌋ ≤ k := Int.floor_mono (by gcongr)
    rcases fl.lt_or_eq with u|u
    · have r : s i < k*J := by
        have a := Int.lt_floor_add_one (s i/J)
        have b : ((⌊s i/J⌋:ℤ):ℝ)+1 ≤ k := by exact_mod_cast u
        exact (div_lt_iff₀ J0).mp (a.trans_le b)
      linarith [pr.2]
    · have r : t (φ i) = s i - k*J := by rw [hφ,reduceTime,u]
      have w : φ i < φ j := mono.lt_iff_lt.mp (by rw [r,red]; linarith)
      have y := (prev_between mono w 0).1
      linarith
  unfold bill sumPeak
  have c : (I.length:ℝ) ≤ n := by
    have := Fintype.card_le_of_injective φ inj
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have w : ∑ j, peak q (prev V.t0 s j) (s j) S ≤
      ∑ i, peak q (prev 0 t i) (t i) (ring J V S) := by
    refine (Finset.sum_le_sum fun j _ => key j).trans ?_
    rw [← Finset.sum_image (s:=Finset.univ) (g:=φ)
      (f:=fun i => peak q (prev 0 t i) (t i) (ring J V S)) (fun a _ b _ h => inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => peak_nn ..
  linarith

#print axioms mix_exists
#print axioms bill_cmp
end P84B
