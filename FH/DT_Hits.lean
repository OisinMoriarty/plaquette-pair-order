/-
Geometry of every half-action meeting a spatial tile. The reconstructed bins control the first site and original integer time cell.
-/
import FH.DT_Bins
import FH.DT_Face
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

open Classical
def Hits (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (U : Tile) (e : TE) : Prop :=
  ∃ b ∈ cutActs m y e, b.f = U.f ∧ b.foot ∈ U.region (cutBox m hm y)

variable {m : ℕ} {hm : 0 < m} {y : Site × ℝ} {U V : Tile} {e : TE}

theorem hits_crs (h : Hits m hm y U e) : Crs m y.1 e.2 := by
  obtain ⟨b,hb,_⟩ := h
  exact crs_iff.1 (List.ne_nil_of_mem hb)

theorem int_Ico {x a b : ℤ} (h : (x:ℝ) ∈ Set.Ico (a:ℝ) b) : x ∈ Finset.Ico a b :=
  Finset.mem_Ico.2 ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem hits_loc (h : Hits m hm y U e) :
    normal U.f (lf m y.1 (src e)) = normal U.f y.1 + m - 1 ∧
    along U.f (lf m y.1 (src e)) ∈ spanX m (along U.f y.1) U.j U.k1 ∧
    liftR m y.2 e.1 ∈ ivlt (cutBox m hm y) U.j U.k2 := by
  have cr := hits_crs h
  obtain ⟨v,hv,hf,hr⟩ := h
  rcases e with ⟨s,e⟩
  cases e with
  | pin => simp [cutActs] at hv
  | move x hor a b a' b' =>
    change lf m y.1 (nbr x hor) ≠ nbr (lf m y.1 x) hor at cr
    have ce := cr
    unfold lf at ce
    simp only [cutActs,ce,if_false] at hv
    have se : src (s,FreeEvent.move x hor a b a' b') = x := rfl
    rw [se]
    cases hor
    · have ne : liftZ m y.1.2 (x.2+1) ≠ liftZ m y.1.2 x.2+1 := fun h => cr (Prod.ext rfl h)
      have h := (wrap hm ne).1
      simp only [Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      all_goals
        simp only at hf
        rw [← hf]
        simp only [Tile.region,← hf,Set.mem_prod,nbr,Bool.false_eq_true,if_false] at hr
        exact ⟨h,int_Ico hr.1,hr.2⟩
    · have ne : liftZ m y.1.1 (x.1+1) ≠ liftZ m y.1.1 x.1+1 := fun h => cr (Prod.ext h rfl)
      have h := (wrap hm ne).1
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      all_goals
        simp only at hf
        rw [← hf]
        simp only [Tile.region,← hf,Set.mem_prod,nbr,if_true] at hr
        exact ⟨h,int_Ico hr.1,hr.2⟩

theorem hit_bin (h : Hits m hm y U e) : binOf m y U e ∈ bins m hm y U := by
  obtain ⟨_,x,t⟩ := hits_loc h
  exact Finset.mem_product.2 ⟨x, Finset.mem_Icc.2 ⟨Int.floor_mono t.1,Int.floor_mono t.2.le⟩⟩

theorem hit_unique (hd : b₀ ∣ m) (u : Hits m hm y U e) (v : Hits m hm y V e)
    (f : U.f = V.f) (j : U.j = V.j) : U = V := by
  obtain ⟨_,x,t⟩ := hits_loc u
  obtain ⟨_,z,s⟩ := hits_loc v
  rw [f,j] at x
  rw [j] at t
  have a := xidx hd x z
  have b := tidx t s
  cases U; cases V; simp only at f j a b; congr

theorem hit_key {h : THist} {e f : TE} (reg : RegT m (0,0) h)
    (he : e ∈ h.2) (ue : Hits m hm y U e) (hf : f ∈ h.2) (uf : Hits m hm y U f)
    (same : binOf m y U e = binOf m y U f) : key f = key e := by
  have nt := (hits_loc ue).1.trans (hits_loc uf).1.symm
  have atg : along U.f (lf m y.1 (src e)) = along U.f (lf m y.1 (src f)) := congrArg Prod.fst same
  have eql : lf m y.1 (src e) = lf m y.1 (src f) := by
    unfold along at atg
    unfold normal at nt
    cases ht : firstAxis U.f <;> simp only [ht,Bool.false_eq_true,if_false,if_true] at nt atg
    · exact Prod.ext atg nt
    · exact Prod.ext nt atg
  have e0 := congrArg (FHG.redT m) eql
  rw [red_lf hm, red_lf hm] at e0
  exact Prod.ext (bx_uniq hm (key_src reg hf).2 (key_src reg he).2 e0.symm)
    (floor_orig hm (reg.rng _ hf) (reg.rng _ he) (v := y.2) (congrArg Prod.snd same.symm))


theorem filter_bound (Q : Box) (U : Tile) (l : List Action) :
    (l.filter fun b => b.f=U.f ∧ b.foot ∈ U.region Q).length ≤ (l.filter fun b => b.f=U.f).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases f : b.f=U.f
    · by_cases t : b.foot ∈ U.region Q
      · simpa [f,t] using ih
      · simpa [f,t] using ih.trans (Nat.le_succ _)
    · simpa [f] using ih

theorem hit_le (e : TE) :
    (((cutActs m y e).filter fun b => b.f=U.f ∧ b.foot ∈ U.region (cutBox m hm y)).length : ℝ) ≤
      tick (Hits m hm y U e) := by
  unfold tick
  split
  next h =>
    have k := filter_bound (cutBox m hm y) U (cutActs m y e)
    have l : (((cutActs m y e).filter fun b => b.f=U.f).map (·.t)).length ≤ 1 := by
      rcases face_time m y U.f e with e|⟨e,_⟩ <;> simp [e]
    rw [List.length_map] at l
    exact_mod_cast k.trans l
  next h =>
    rw [List.filter_eq_nil_iff.2 (fun b hb c => h ⟨b,hb,of_decide_eq_true c⟩)]
    simp

theorem kp_le (h : THist) :
    (KP (cutBox m hm y) (cutRec m y h) U : ℝ) ≤ wsum h.2 (fun e => tick (Hits m hm y U e)) := by
  unfold KP onTile cutRec
  dsimp only
  generalize h.2 = l
  induction l with
  | nil => simp [wsum]
  | cons e l ih =>
    rw [List.map_cons,List.flatten_cons,List.filter_append,List.length_append,Nat.cast_add]
    exact add_le_add (hit_le e) ih

theorem one_face (hd : b₀ ∣ m) (hm : 0 < m) (j : ℕ) (y : Site × ℝ) (e : TE) (f : Face) :
    (∑ U ∈ tilesAt j, if U.f = f then tick (Hits m hm y U e) else 0) ≤ 1 := by
  by_cases h : ∃ U ∈ tilesAt j, U.f=f ∧ Hits m hm y U e
  · obtain ⟨V,hv,vf,vh⟩ := h
    refine le_trans (Finset.sum_le_sum (g := fun U => if U=V then (1:ℝ) else 0) ?_) ?_
    · intro U hu
      dsimp only
      by_cases q : U.f=f ∧ Hits m hm y U e
      · have z := hit_unique hd q.2 vh (q.1.trans vf.symm) ((mem_tilesAt_D.1 hu).1.trans (mem_tilesAt_D.1 hv).1.symm)
        subst U; simp [tick,vf,vh]
      · by_cases a : U.f=f
        · have b : ¬ Hits m hm y U e := fun h => q ⟨a,h⟩
          simp [tick,a,b]; split <;> norm_num
        · simp [a]; split <;> norm_num
    · rw [Finset.sum_ite_eq',if_pos hv]
  · refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) zero_le_one
    intro U hu
    by_cases f' : U.f=f
    · simp [tick,f',show ¬ Hits m hm y U e from fun h' => h ⟨U,hu,f',h'⟩]
    · simp [f']

theorem all_faces (hd : b₀ ∣ m) (hm : 0 < m) (j : ℕ) (y : Site × ℝ) (e : TE) :
    (∑ U ∈ tilesAt j, tick (Hits m hm y U e)) ≤ 6 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun f _ => one_face hd hm j y e f)
  rw [Finset.sum_comm] at h
  simpa [show Fintype.card Face = 6 by decide] using h

end FH.DT
#print axioms FH.DT.kp_le
#print axioms FH.DT.all_faces
#print axioms FH.DT.hit_key

