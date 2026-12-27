/-
A time cut of a toroidal window with prescribed actions, markers and a load.
The cut is at a real time b+δ, and costs 9 d² whatever the heights are.
-/
import FH.P84A_Offset
import FH.P84A_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε δ s : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {N l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

/-- What a time cut uses of a potential. Fixed markers preserve all of it. -/
structure Quiet (ε : ℝ) (Φ : MPot) : Prop where
  reads : ∀ X h h', AgreeOn X h h' → Φ X h [] = Φ X h' []
  bound : ∃ β, Envelope Φ β
  conn : ∀ X, ¬ FH.B.Conn X → ∀ h, Φ X h [] = 0
  meas : ∀ X w (n : ℕ) (us : Fin n → List Unit1 × Bool),
    Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ []

/-- The potential with its markers fixed in the chart of each support. -/
def marked (Φ : MPot) (f : Finset Cell → FHG.Marks) : MPot := fun X h _ => Φ X h (f X)

theorem quiet (h : FHGR.U.PotOkM ε Φ) (f : Finset Cell → FHG.Marks) :
    Quiet ε (marked Φ f) := by
  obtain ⟨β,r⟩ := envelope h.toPotOkM
  exact ⟨fun X p q g => h.reads X p q _ _ g rfl,⟨β,fun X p _ => r.major X p _,r.norm⟩,
    fun X g p => h.conn X g p _,fun X w n us => h.meas X w _ n us⟩

theorem path_relabel_real (p : Temporal.Path s l l' w y z) (e : Site ≃ Site) :
    Temporal.Path s (l.map (R3.tmap e 0)) (l'.map (R3.tmap e 0))
      (fun x => w (e.symm x)) (fun x => y (e.symm x)) (fun x => z (e.symm x)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine List.pairwise_map.2 ?_
    simpa [R3.tmap] using p.first_order
  · refine List.pairwise_map.2 ?_
    simpa [R3.tmap] using p.last_order
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hq
    simpa [R3.tmap] using p.first_time _ hv
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hq
    simpa [R3.tmap] using p.last_time _ hv
  · rw [R3.run_map,p.first_run]
    rfl
  · rw [R3.run_map,p.last_run]
    rfl

theorem agree_before (p : Temporal.Path s l l' w y z) (h : ∀ t ∈ X, (t.2:ℝ)+1 ≤ s) :
    AgreeOn X ⟨w,l++l'⟩ ⟨w,l⟩ := by
  intro q hq
  have u (t) (ht : t ∈ cellTime q.2) : t ≤ s := ht.2.le.trans (h q hq)
  refine ⟨fun t ht => congrFun (p.wordL (u t ht)) _,?_⟩
  have e : (l'.filter fun a => a.t ∈ cellTime q.2 ∧ ∃ x ∈ a.us, x.x = q.1) = [] := by
    refine List.filter_eq_nil_iff.2 fun a ha k => ?_
    exact (p.last_time a ha).not_ge (u _ (of_decide_eq_true k).1)
  simp only [List.filter_append,e,List.append_nil]

theorem agree_after (p : Temporal.Path s l l' w y z) (h : ∀ t ∈ X, s ≤ (t.2:ℝ)) :
    AgreeOn X ⟨w,l++l'⟩ ⟨y,l'⟩ := by
  intro q hq
  have u (t) (ht : t ∈ cellTime q.2) : s ≤ t := (h q hq).trans ht.1
  refine ⟨fun t ht => congrFun (p.wordR (u t ht)) _,?_⟩
  have e : (l.filter fun a => a.t ∈ cellTime q.2 ∧ ∃ x ∈ a.us, x.x = q.1) = [] := by
    refine List.filter_eq_nil_iff.2 fun a ha k => ?_
    exact (p.first_time a ha).not_ge (u _ (of_decide_eq_true k).1)
  simp only [List.filter_append,e,List.nil_append]

namespace Quiet
variable (hΦ : Quiet ε Φ)
include hΦ

theorem summed (d : ℕ) (a b : ℤ) (h : History) : Summable (contribution Φ d a b h) := by
  obtain ⟨β,r⟩ := hΦ.bound
  refine (r.charge (block d a b) zero_le_one (fun X hx => ?_)).1
  obtain ⟨hc,p,-⟩ := contribution_info hx
  obtain ⟨z,hz,hs⟩ := share_hit p
  refine ⟨z,Finset.mem_product.2 ⟨hs,Finset.mem_Ico.2 (hc.2.2 z hz)⟩,hz,?_⟩
  rw [one_mul]
  exact (r.cost _).trans (r.scale _)

theorem left (p : Temporal.Path s l l' w y z) (h : ∀ t ∈ X, (t.2:ℝ)+1 ≤ s) :
    Φ X (localH d X ⟨w,l++l'⟩) [] = Φ X (localH d X ⟨w,l⟩) [] := by
  apply hΦ.reads
  unfold localH R3.hmap
  rw [List.map_append]
  exact agree_before (path_relabel_real p _) h

theorem right (p : Temporal.Path s l l' w y z) (h : ∀ t ∈ X, s ≤ (t.2:ℝ)) :
    Φ X (localH d X ⟨w,l++l'⟩) [] = Φ X (localH d X ⟨y,l'⟩) [] := by
  apply hΦ.reads
  unfold localH R3.hmap
  rw [List.map_append]
  exact agree_after (path_relabel_real p _) h

/-- Every support which is not on one side meets the cell layer of the cut. -/
theorem crossing (δ0 : 0 < δ) (δ1 : δ < 1)
    (p : Temporal.Path (offset b δ) l l' w y z) (ab : a ≤ b) (bc : b < c)
    (f : contribution Φ d a c ⟨w,l++l'⟩ X -
      (contribution Φ d a b ⟨w,l⟩ X + contribution Φ d (b+1) c ⟨y,l'⟩ X) ≠ 0) :
    (∃ x ∈ plane d b, x ∈ X) ∧ contribution Φ d a c ⟨w,l++l'⟩ X -
      (contribution Φ d a b ⟨w,l⟩ X + contribution Φ d (b+1) c ⟨y,l'⟩ X) =
        contribution Φ d a c ⟨w,l++l'⟩ X := by
  have hl : ¬ contained d a b X := by
    intro h
    have h' : contained d a c X :=
      ⟨h.1,h.2.1,fun x hx => ⟨(h.2.2 x hx).1,(h.2.2 x hx).2.trans bc⟩⟩
    obtain ⟨x,hx⟩ := h.1
    have no : ¬ contained d (b+1) c X := fun r => by
      have := (h.2.2 x hx).2
      have := (r.2.2 x hx).1
      omega
    refine f ?_
    unfold contribution
    rw [if_pos h',if_pos h,if_neg no,add_zero,hΦ.left p (fun t ht => ?_),sub_self]
    have : (t.2:ℝ)+1 ≤ b := by exact_mod_cast (h.2.2 t ht).2
    unfold offset
    linarith
  have hr : ¬ contained d (b+1) c X := by
    intro h
    have h' : contained d a c X :=
      ⟨h.1,h.2.1,fun x hx => ⟨by have := (h.2.2 x hx).1; omega,(h.2.2 x hx).2⟩⟩
    refine f ?_
    unfold contribution
    rw [if_pos h',if_neg hl,if_pos h,zero_add,hΦ.right p (fun t ht => ?_),sub_self]
    have : (b:ℝ)+1 ≤ t.2 := by exact_mod_cast (h.2.2 t ht).1
    unfold offset
    linarith
  have e : contribution Φ d a c ⟨w,l++l'⟩ X -
      (contribution Φ d a b ⟨w,l⟩ X + contribution Φ d (b+1) c ⟨y,l'⟩ X) =
        contribution Φ d a c ⟨w,l++l'⟩ X := by
    unfold contribution
    rw [if_neg hl,if_neg hr,zero_add,sub_zero]
  refine ⟨?_,e⟩
  rw [e] at f
  obtain ⟨h,m,n⟩ := contribution_info f
  have conn : FH.B.Conn X := by by_contra k; exact n (hΦ.conn X k _)
  obtain ⟨u,hu,tu⟩ : ∃ u ∈ X, u.2 < b+1 := by
    by_contra! k
    exact hr ⟨h.1,h.2.1,fun t ht => ⟨k t ht,(h.2.2 t ht).2⟩⟩
  obtain ⟨v,hv,tv⟩ : ∃ v ∈ X, b ≤ v.2 := by
    by_contra! k
    exact hl ⟨h.1,h.2.1,fun t ht => ⟨(h.2.2 t ht).1,k t ht⟩⟩
  rcases (show u.2 ≤ b by omega).lt_or_eq with q|q
  · exact meet_plane m h.2.1 conn hu hv q tv
  exact ⟨u,Finset.mem_product.2 ⟨in_band m h.2.1 hu,Finset.mem_singleton.2 q⟩,hu⟩

theorem cut_energy (δ0 : 0 < δ) (δ1 : δ < 1)
    (p : Temporal.Path (offset b δ) l l' w y z) (ab : a ≤ b) (bc : b < c) (d : ℕ) :
    |energy Φ d a c ⟨w,l++l'⟩ - (energy Φ d a b ⟨w,l⟩ + energy Φ d (b+1) c ⟨y,l'⟩)| ≤
      9 * (d:ℝ)^2 := by
  obtain ⟨β,r⟩ := hΦ.bound
  have k := r.charge (f:=fun X => contribution Φ d a c ⟨w,l++l'⟩ X -
      (contribution Φ d a b ⟨w,l⟩ X + contribution Φ d (b+1) c ⟨y,l'⟩ X))
    (plane d b) zero_le_one (by
      intro X hx
      obtain ⟨⟨u,hu,hm⟩,e⟩ := hΦ.crossing δ0 δ1 p ab bc hx
      refine ⟨u,hu,hm,?_⟩
      beta_reduce
      rw [e,one_mul]
      exact (r.cost _).trans (r.scale _))
  have sm := hΦ.summed d
  unfold energy
  rw [← (sm a b ⟨w,l⟩).tsum_add (sm (b+1) c ⟨y,l'⟩),
    ← (sm a c ⟨w,l++l'⟩).tsum_sub ((sm a b ⟨w,l⟩).add (sm (b+1) c ⟨y,l'⟩))]
  exact k.2.trans_eq (by rw [one_mul,plane_card]; push_cast; rfl)

end Quiet

theorem cut_occ_offset (p : Temporal.Path (offset b δ) l l' w y z) (ab : a ≤ b) (bc : b ≤ c)
    (d : ℕ) : occOffset d a c δ w (l++l') = occOffset d a b δ w l + occOffset d b c δ y l' := by
  have x : offset a δ ≤ offset b δ := by unfold offset; have : (a:ℝ) ≤ b := by exact_mod_cast ab
                                         linarith
  have x' : offset b δ ≤ offset c δ := by unfold offset; have : (b:ℝ) ≤ c := by exact_mod_cast bc
                                          linarith
  unfold occOffset
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cnt_ii w (l++l') (sites d) (offset a δ) (offset b δ)) (cnt_ii _ _ _ _ _)]
  congr 1
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le x] at ht
    simp only [p.wordL ht.2]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le x'] at ht
    simp only [p.wordR ht.1]

theorem Quiet.cut_price (hΦ : Quiet ε Φ) (δ0 : 0 < δ) (δ1 : δ < 1)
    (p : Temporal.Path (offset b δ) l l' w y z)
    (ab : a < b) (bc : b < c) (P : Params) (d : ℕ) :
    |priceOffset P Φ d a c δ w (l++l') -
      (priceOffset P Φ d a b δ w l + priceOffset P Φ d b c δ y l')| ≤ 9 * (d:ℝ)^2 := by
  unfold priceOffset
  rw [cut_occ_offset p ab.le bc.le]
  refine le_trans (le_of_eq ?_) (hΦ.cut_energy δ0 δ1 p (show a+1 ≤ b by omega) bc d)
  congr 1
  ring

/-- Events together with the prescribed actions of the window. -/
def slabT (d : ℕ) (N : List Timed) (L : List Ev) := chron (N ++ acts d L)

/-- Density of a window with prescribed actions N and load ω. -/
def loaded (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (δ : ℝ) (N : List Timed)
    (ω : Word → List Timed → ℝ≥0∞) (i k : PA.KT d) (L : List Ev) : ℝ≥0∞ :=
  if legal d L ∧ run (slabT d N L) (canonicalWord i) = some (canonicalWord k) then
    er (factor P L) * er (Real.exp (priceOffset P Φ d a b δ (canonicalWord i) (slabT d N L))) *
      ω (canonicalWord i) (slabT d N L)
  else 0

theorem slab_cut (nN : ∀ q ∈ N, q.t ≠ s) (ht : ∀ q ∈ L, q.1 ≠ s) :
    slabT d N L = slabT d (before s N) (early s L) ++ slabT d (after s N) (late s L) := by
  have f : ∀ y ∈ N ++ acts d L, y.t ≠ s := by
    intro y hy
    rcases List.mem_append.1 hy with h|h
    · exact nN y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 h
    exact ht x hx
  unfold slabT
  rw [concat f]
  unfold before after early late acts
  simp only [List.filter_append,List.filter_map]
  rfl

theorem slab_path
    (left : run (slabT d (before s N) (early s L)) w = some y)
    (right : run (slabT d (after s N) (late s L)) y = some z) :
    Temporal.Path s (slabT d (before s N) (early s L)) (slabT d (after s N) (late s L)) w y z := by
  refine ⟨chron_so _,chron_so _,?_,?_,left,right⟩
  · intro q hq
    rcases List.mem_append.1 ((FH.Fin.chron_perm _).mem_iff.1 hq) with h|h
    · exact of_decide_eq_true (List.mem_filter.1 h).2
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 h
    exact of_decide_eq_true (List.mem_filter.1 he).2
  · intro q hq
    rcases List.mem_append.1 ((FH.Fin.chron_perm _).mem_iff.1 hq) with h|h
    · exact of_decide_eq_true (List.mem_filter.1 h).2
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 h
    exact of_decide_eq_true (List.mem_filter.1 he).2

theorem recover_slab (hd : 0 < d) (hN : InRegion (sites d) N)
    (r : run (slabT d N L) (canonicalWord i) = some w) : canonicalWord (PA.res d w) = w := by
  have q : InRegion (sites d) (slabT d N L) := by
    intro x hx
    rcases List.mem_append.1 ((FH.Fin.chron_perm _).mem_iff.1 hx) with h|h
    · exact hN x h
    exact in_region hd L x h
  have h := canonical q (i:=rsw (sites d) (perW i)) r
  have eq : rsw (sites d) (perW (PA.res d w)) = rsw (sites d) w := by
    funext x
    exact PA.res_eq.mp (PA.res_perW _) x x.2
  rw [canonicalWord,eq,h]

/-- The pointwise cut, with a load which splits at this seam. -/
theorem loaded_cut (hd : 0 < d) (hΦ : Quiet ε Φ) (δ0 : 0 < δ) (δ1 : δ < 1)
    (hN : InRegion (sites d) N) (nN : ∀ q ∈ N, q.t ≠ offset b δ)
    (ht : ∀ q ∈ L, q.1 ≠ offset b δ) (ab : a < b) (bc : b < c) (P : Params)
    {ω ω₁ ω₂ : Word → List Timed → ℝ≥0∞}
    (load : ∀ (w y z : Word) (l l' : List Timed), Temporal.Path (offset b δ) l l' w y z →
      ω w (l++l') ≤ ω₁ w l * ω₂ y l') (i k : PA.KT d) :
    loaded P Φ d a c δ N ω i k L ≤ er (Real.exp (9*(d:ℝ)^2)) *
      ∑ m, loaded P Φ d a b δ (before (offset b δ) N) ω₁ i m (early (offset b δ) L) *
        loaded P Φ d b c δ (after (offset b δ) N) ω₂ m k (late (offset b δ) L) := by
  by_cases g : legal d L ∧ run (slabT d N L) (canonicalWord i) = some (canonicalWord k)
  swap
  · rw [loaded,if_neg g]; exact zero_le _
  have r := g.2
  rw [slab_cut nN ht,FH.Fin.run_append] at r
  obtain ⟨v,e,f⟩ := Option.bind_eq_some_iff.mp r
  have hv := recover_slab hd (fun q hq => hN q (List.mem_filter.1 hq).1) e
  set m := PA.res d v
  rw [← hv] at e f
  have p := slab_path e f
  refine le_trans ?_ (mul_le_mul_left' (Finset.single_le_sum
    (f:=fun m => loaded P Φ d a b δ (before (offset b δ) N) ω₁ i m (early (offset b δ) L) *
        loaded P Φ d b c δ (after (offset b δ) N) ω₂ m k (late (offset b δ) L))
    (fun _ _ => zero_le _) (Finset.mem_univ m)) _)
  have vl : legal d (early (offset b δ) L) := fun q hq => g.1 q (List.mem_filter.1 hq).1
  have vr : legal d (late (offset b δ) L) := fun q hq => g.1 q (List.mem_filter.1 hq).1
  have loss := (abs_le.mp (hΦ.cut_price δ0 δ1 p ab bc P d)).2
  dsimp only
  unfold loaded
  rw [if_pos g,if_pos ⟨vl,e⟩,if_pos ⟨vr,f⟩,factor_cut P ht,ENNReal.ofReal_mul (factor_nn _ _),
    slab_cut nN ht]
  have x := expE_split loss
  refine (mul_le_mul' (mul_le_mul_left' x _) (load _ _ _ _ _ p)).trans_eq ?_
  ac_rfl
where
  expE_split {x y z t : ℝ} (h : x - (y+z) ≤ t) :
      er (Real.exp x) ≤ er (Real.exp t) * (er (Real.exp y) * er (Real.exp z)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

#print axioms quiet
#print axioms Quiet.cut_price
#print axioms loaded_cut
end FH.P84A
