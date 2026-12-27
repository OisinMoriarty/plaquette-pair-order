/-
Spans of toroidal slabs with nodes, markers and tests: the actual matrix density,
its time cut and its bare form.
-/
import FH.P84A_MarkCut
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε δ s : ℝ} {d n : ℕ} {X : Finset Cell}
  {a b c : ℤ} {L : List Ev} {N l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

/-- Loads which are measurable along every tame list. -/
def LM (ω : Word → List Timed → ℝ≥0∞) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {A : Ω → List Timed}, FH.P.TameA A →
    ∀ w, Measurable fun x => ω w (A x)

/-- Measurability of a slab test, whose first argument is its starting word. -/
def TM' (τ : PA.KT d → List Timed → ℝ≥0∞) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {A : Ω → List Timed}, FH.P.TameA A →
    ∀ m, Measurable fun x => τ m (A x)

theorem tame_filter {Ω : Type} [MeasurableSpace Ω] {A : Ω → List Timed}
    (h : FH.P.TameA A) {p : ℝ → Bool} (hp : MeasurableSet {t | p t = true}) :
    FH.P.TameA fun x => (A x).filter fun a => p a.t := by
  obtain ⟨A',h,e⟩ := h
  refine ⟨fun x => (A' x).filter fun a => p a.1,?_,fun x => by
    beta_reduce; rw [e,List.filter_map]; rfl⟩
  refine FH.P.Tame.bind h (F := fun _ l => l.filter fun a => p a.1) fun I hI => ?_
  let J : (Fin I.length → Bool) → List ((Ω → ℝ) × FH.P.Tg) :=
    fun b => ((List.finRange I.length).filter b).map I.get
  refine FH.P.Tame.arr (r := fun x i => p ((I.get i).1 x)) (fun i => ?_) J
    (fun b i hi => ?_) fun x => ?_
  · exact (hI _ (List.get_mem I i)) hp
  · obtain ⟨j,-,rfl⟩ := List.mem_map.mp hi
    exact hI _ (List.get_mem I j)
  · have e : I = (List.finRange I.length).map I.get := (List.finRange_map_get I).symm
    show (FH.P.evL I x).filter _ = FH.P.evL (J _) x
    unfold FH.P.evL
    conv_lhs => rw [e]
    show _ = List.map _ (((List.finRange I.length).filter _).map I.get)
    rw [List.map_map,List.map_map,List.filter_map]
    rfl

theorem Quiet.energy_meas (hΦ : Quiet ε Φ) {Ω : Type} [MeasurableSpace Ω]
    {A : Ω → List Timed} (h : FH.P.TameA A) (d : ℕ) (a b : ℤ) (w : Word) :
    Measurable fun ω => energy Φ d a b ⟨w,A ω⟩ := by
  refine FH.P.meas_tsum (fun X => ?_) (fun ω => hΦ.summed d a b ⟨w,A ω⟩)
  by_cases c : contained d a b X
  · simp only [contribution,if_pos c]
    let e := chart d (X.image Prod.fst)
    refine Measurable.const_mul ?_ _
    refine (h.shift ((0:ℤ):ℝ) (List.map (R3.umap e.symm))).fn
      (F:=fun l => Φ X ⟨fun x => w (e.symm.symm x),l⟩ []) fun I hI => ?_
    have q : ∀ x, (FH.P.evL I x).map FH.P.tmd =
        List.ofFn fun i : Fin I.length =>
          (⟨(I.get i).1 x,(I.get i).2.1,(I.get i).2.2⟩ : Timed) := fun x => by
      unfold FH.P.evL
      rw [List.map_map]
      conv_lhs => rw [← List.ofFn_get I]
      rw [List.map_ofFn]
      rfl
    simp only [q]
    exact (hΦ.meas X _ I.length fun i => (I.get i).2).comp
      (measurable_pi_lambda _ fun i => hI _ (List.get_mem I i))
  · simp only [contribution,if_neg c]
    exact measurable_const

theorem slabT_tame (d : ℕ) (N : List Timed) (ev : Fin n → FreeEvent) :
    FH.P.TameA fun ts : Fin n → ℝ => slabT d N (lst ts ev) := by
  have h : FH.P.TameA fun ts : Fin n → ℝ => R4.bT d ts ev :=
    FH.P.TameA.ofFn fun j => (tunits d (ev j),(ev j).isPin)
  simp only [slabT,acts_lst]
  exact ((FH.P.TameA.const N).append h).chron

def loadedS (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (δ : ℝ) (N : List Timed)
    (ω : Word → List Timed → ℝ≥0∞) (i k : PA.KT d) : Integrand :=
  FH.HX.Sh.up fun _ ts ev => loaded P Φ d a b δ N ω i k (lst ts ev)

theorem loadedS_list {ω : Word → List Timed → ℝ≥0∞} (hs : FH.HX.Cu.Srt L) :
    loadedS P Φ d a b δ N ω i k L = loaded P Φ d a b δ N ω i k L := by
  obtain ⟨n,ts,ev,h',rfl⟩ := srt_get L hs
  unfold loadedS
  rw [← ms_list,up_eq _ _ h']

theorem loadedS_mm (hΦ : Quiet ε Φ) {ω : Word → List Timed → ℝ≥0∞} (hω : LM ω) :
    MM (loadedS P Φ d a b δ N ω i k) := by
  refine up_meas _ (fun n ev => ?_)
  have h := slabT_tame d N ev
  simp only [loaded,factor_lst,legal_lst]
  refine Measurable.ite ?_ ((measurable_const.mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ?_))).mul (hω h _)) measurable_const
  · exact (MeasurableSet.const _).inter (measurableSet_setOf.mpr
      (h.run _ (fun o => o = some (canonicalWord k))))
  · exact ((h.occ (canonicalWord i) (fun v => (count (sites d) v : ℝ))
      (offset a δ) (offset b δ)).const_mul (P.τ * P.μ)).add (hΦ.energy_meas h _ _ _ _)

/-- The loaded window integral. -/
def loadedW (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (δ : ℝ) (N : List Timed)
    (ω : Word → List Timed → ℝ≥0∞) (i k : PA.KT d) : ℝ≥0∞ :=
  J (offset a δ) (offset b δ) (loadedS P Φ d a b δ N ω i k)

theorem offset_mono (h : a ≤ b) : offset a δ ≤ offset b δ := by
  unfold offset
  exact add_le_add_right (Int.cast_le.mpr h) _

theorem loadedW_cut (hd : 0 < d) (hΦ : Quiet ε Φ) (δ0 : 0 < δ) (δ1 : δ < 1)
    (hN : InRegion (sites d) N) (nN : ∀ q ∈ N, q.t ≠ offset b δ)
    (ab : a < b) (bc : b < c) (P : Params) {ω ω₁ ω₂ : Word → List Timed → ℝ≥0∞}
    (m₁ : LM ω₁) (m₂ : LM ω₂)
    (load : ∀ (w y z : Word) (l l' : List Timed), Temporal.Path (offset b δ) l l' w y z →
      ω w (l++l') ≤ ω₁ w l * ω₂ y l') (i k : PA.KT d) :
    loadedW P Φ d a c δ N ω i k ≤ er (Real.exp (9*(d:ℝ)^2)) *
      ∑ m, loadedW P Φ d a b δ (before (offset b δ) N) ω₁ i m *
        loadedW P Φ d b c δ (after (offset b δ) N) ω₂ m k := by
  have h1 (m) := loadedS_mm (P:=P) (a:=a) (b:=b) (δ:=δ) (i:=i) (k:=m)
    (N:=before (offset b δ) N) hΦ m₁
  have h2 (m) := loadedS_mm (P:=P) (a:=b) (b:=c) (δ:=δ) (i:=m) (k:=k)
    (N:=after (offset b δ) N) hΦ m₂
  let G : Integrand := fun M => ∑ m, link (offset a δ) (offset b δ) (offset c δ)
    (loadedS P Φ d a b δ (before (offset b δ) N) ω₁ i m)
    (loadedS P Φ d b c δ (after (offset b δ) N) ω₂ m k) M
  have mG : MM G := fun n ev => Finset.measurable_sum _ fun m _ => meas_link (h1 m) (h2 m) n ev
  have eG : J (offset a δ) (offset c δ) G = ∑ m,
      loadedW P Φ d a b δ (before (offset b δ) N) ω₁ i m *
        loadedW P Φ d b c δ (after (offset b δ) N) ω₂ m k := by
    unfold G
    rw [FH.DT.Charge.J_sum _ (fun m => meas_link (h1 m) (h2 m))]
    exact Finset.sum_congr rfl fun m _ =>
      integrate_link (offset_mono ab.le) (offset_mono bc.le) (h1 m) (h2 m)
  rw [← eG,← J_mul mG,loadedW]
  refine J_le (Set.countable_singleton (offset b δ)) fun n ts ev t g => ?_
  rw [ms_list]
  have q := srt_ofFn ev t.1
  have p : ∀ e ∈ lst ts ev, offset a δ < e.1 ∧ e.1 < offset c δ := by
    intro e he
    obtain ⟨r,rfl⟩ := List.mem_ofFn.1 he
    exact t.2 r
  have g' : ∀ e ∈ lst ts ev, e.1 ≠ offset b δ := by
    intro e he
    obtain ⟨r,rfl⟩ := List.mem_ofFn.1 he
    exact g r
  refine (loadedS_list q).le.trans ((loaded_cut hd hΦ δ0 δ1 hN nN g' ab bc P load i k).trans_eq ?_)
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  unfold link
  have q1 : Srt (early (offset b δ) (lst ts ev)) := List.Pairwise.filter _ q
  have q2 : Srt (late (offset b δ) (lst ts ev)) := List.Pairwise.filter _ q
  have s1 : sectionM (offset a δ) (offset b δ) (lst ts ev) = _ :=
    low_section (fun e he => (p e he).1) _
  have s2 : sectionM (offset b δ) (offset c δ) (lst ts ev) = _ :=
    high_section (fun e he => (p e he).2) _
  change _ = loadedS _ _ _ _ _ _ _ _ _ _ (sectionM (offset a δ) (offset b δ) (lst ts ev)) *
    loadedS _ _ _ _ _ _ _ _ _ _ (sectionM (offset b δ) (offset c δ) (lst ts ev))
  rw [s1,s2,loadedS_list q1,loadedS_list q2]

/-! ## Spans of slabs -/

def between (s t : ℝ) (l : List Timed) := after s (before t l)

/-- One test for each slab, given its own starting word and its own actions. -/
def spanLoad (τ : ℕ → PA.KT d → List Timed → ℝ≥0∞) (S : ℕ → ℝ) (i k : ℕ) :
    Word → List Timed → ℝ≥0∞ := fun w l =>
  ∏ j ∈ Finset.Ico i k, τ j (PA.res d (wordAt w l (S j))) (between (S j) (S (j+1)) l)

theorem tame_between {Ω : Type} [MeasurableSpace Ω] {A : Ω → List Timed}
    (h : FH.P.TameA A) (s t : ℝ) : FH.P.TameA fun x => between s t (A x) :=
  tame_filter (tame_filter h (p:=fun u => decide (u < t)) (by simp only [decide_eq_true_eq]; exact measurableSet_lt measurable_id measurable_const))
    (p:=fun u => decide (s < u)) (by simp only [decide_eq_true_eq]; exact measurableSet_lt measurable_const measurable_id)

theorem spanLoad_meas {τ : ℕ → PA.KT d → List Timed → ℝ≥0∞} (h : ∀ j, TM' (τ j))
    (S : ℕ → ℝ) (i k : ℕ) : LM (spanLoad τ S i k) := by
  intro Ω _ A a w
  refine Finset.measurable_prod _ fun j _ => ?_
  have e : (fun x => τ j (PA.res d (wordAt w (A x) (S j))) (between (S j) (S (j+1)) (A x))) =
      fun x => ∑ m : PA.KT d, (if PA.res d (wordAt w (A x) (S j)) = m then 1 else 0) *
        τ j m (between (S j) (S (j+1)) (A x)) := by
    funext x
    simp
  rw [e]
  exact Finset.measurable_sum _ fun m _ =>
    (a.word w measurable_const (fun v => if PA.res d v = m then (1:ℝ≥0∞) else 0)).mul
      (h j (tame_between a _ _) m)

theorem spanLoad_split {τ : ℕ → PA.KT d → List Timed → ℝ≥0∞} {S : ℕ → ℝ} (mono : Monotone S)
    {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (p : Temporal.Path (S j) l l' w y z) :
    spanLoad τ S i k w (l++l') = spanLoad τ S i j w l * spanLoad τ S j k y l' := by
  unfold spanLoad
  rw [← Finset.prod_Ico_consecutive _ ij jk]
  congr 1
  · refine Finset.prod_congr rfl fun r hr => ?_
    have h := Finset.mem_Ico.mp hr
    rw [p.wordL (mono h.2.le)]
    congr 1
    have e : between (S r) (S (r+1)) l' = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
      have m := List.mem_filter.1 (List.mem_filter.1 hq).1
      exact ((p.last_time q m.1).trans (of_decide_eq_true m.2)).not_ge
        (mono (show r+1 ≤ j by omega))
    unfold between before after at e ⊢
    rw [List.filter_append,List.filter_append,e,List.append_nil]
  · refine Finset.prod_congr rfl fun r hr => ?_
    have h := Finset.mem_Ico.mp hr
    rw [p.wordR (mono h.1)]
    congr 1
    have e : between (S r) (S (r+1)) l = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
      have m := List.mem_filter.1 hq
      exact ((of_decide_eq_true m.2).trans (p.first_time q (List.mem_filter.1 m.1).1)).not_ge
        (mono h.1)
    unfold between before after at e ⊢
    rw [List.filter_append,List.filter_append,e,List.nil_append]

/-- The integer base of slab j, for slabs of height d. -/
def level (a : ℤ) (d j : ℕ) : ℤ := a+(j:ℤ)*d
def seamAt (a : ℤ) (d : ℕ) (δ : ℝ) (j : ℕ) : ℝ := offset (level a d j) δ

theorem level_mono (a : ℤ) (d : ℕ) : Monotone (level a d) := fun i j h => by
  unfold level
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)) _

theorem level_strict (a : ℤ) (hd : 0 < d) : StrictMono (level a d) := fun i j h => by
  unfold level
  exact add_lt_add_left (mul_lt_mul_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hd)) _

theorem seam_mono (a : ℤ) (d : ℕ) (δ : ℝ) : Monotone (seamAt a d δ) :=
  fun _ _ h => offset_mono (level_mono a d h)

/-- The matrix sum of the slabs i to k with their nodes, markers and tests. -/
def spanV (P : Params) (Φ : MPot) (d : ℕ) (a : ℤ) (δ : ℝ) (N : List Timed)
    (τ : ℕ → PA.KT d → List Timed → ℝ≥0∞) (i k : ℕ) : ℝ≥0∞ :=
  ∑ m, ∑ m', loadedW P Φ d (level a d i) (level a d k) δ
    (between (seamAt a d δ i) (seamAt a d δ k) N) (spanLoad τ (seamAt a d δ) i k) m m'

theorem between_before {r s t : ℝ} (h : s ≤ t) (N : List Timed) :
    before s (between r t N) = between r s N := by
  unfold between before after
  rw [List.filter_filter,List.filter_filter,List.filter_filter]
  refine List.filter_congr fun q _ => ?_
  by_cases x : q.t < s
  · simp [x,x.trans_le h]
  · simp [x]

theorem between_after {r s t : ℝ} (h : r ≤ s) (N : List Timed) :
    after s (between r t N) = between s t N := by
  unfold between before after
  rw [List.filter_filter,List.filter_filter,List.filter_filter]
  refine List.filter_congr fun q _ => ?_
  by_cases x : s < q.t
  · simp [x,h.trans_lt x]
  · simp [x]

/-- The seam inequality of `Stage.Cores`, for the actual V, with constant 9. -/
theorem spanV_cut (hd : 0 < d) (hΦ : Quiet ε Φ) (δ0 : 0 < δ) (δ1 : δ < 1)
    (hN : InRegion (sites d) N) (nN : ∀ q ∈ N, ∀ j, q.t ≠ seamAt a d δ j)
    {τ : ℕ → PA.KT d → List Timed → ℝ≥0∞} (h : ∀ j, TM' (τ j)) (P : Params)
    {i j k : ℕ} (ij : i < j) (jk : j < k) :
    spanV P Φ d a δ N τ i k ≤ er (Real.exp (9*(d:ℝ)^2)) *
      (spanV P Φ d a δ N τ i j * spanV P Φ d a δ N τ j k) := by
  have mono := seam_mono a d δ
  have c (m m' : PA.KT d) := loadedW_cut (b:=level a d j) hd hΦ δ0 δ1
    (N:=between (seamAt a d δ i) (seamAt a d δ k) N)
    (fun q hq => hN q (List.mem_filter.1 (List.mem_filter.1 hq).1).1)
    (fun q hq => nN q (List.mem_filter.1 (List.mem_filter.1 hq).1).1 j)
    (level_strict a hd ij) (level_strict a hd jk) P
    (spanLoad_meas h (seamAt a d δ) i j) (spanLoad_meas h (seamAt a d δ) j k)
    (fun w y z l l' p => (spanLoad_split mono ij.le jk.le p).le) m m'
  refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => c m m').trans ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_left' ?_ _
  change (∑ m, ∑ m', ∑ r, loadedW _ _ _ _ _ _ (before (seamAt a d δ j) _) _ m r *
    loadedW _ _ _ _ _ _ (after (seamAt a d δ j) _) _ r m') ≤ _
  rw [between_before (mono jk.le),between_after (mono ij.le)]
  unfold spanV
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_left' (Finset.single_le_sum (f:=fun r => ∑ m', loadedW P Φ d
    (level a d j) (level a d k) δ (between (seamAt a d δ j) (seamAt a d δ k) N)
      (spanLoad τ (seamAt a d δ) j k) r m') (fun _ _ => zero_le _) (Finset.mem_univ r)) _

/-- Markers that no support inside the window can read do not count. -/
theorem marked_energy (hΦ : FHG.PotOkM ε Φ) {f : Finset Cell → FHG.Marks}
    (v : ∀ X, contained d a b X → ∀ p ∈ f X, (p.1,⌊p.2⌋) ∉ X) (h : History) :
    energy (marked Φ f) d a b h = energy Φ d a b h := by
  refine tsum_congr fun X => ?_
  unfold contribution
  split
  next c =>
    refine congrArg _ (hΦ.reads X _ _ _ _ (fun _ _ => ⟨fun _ _ => rfl,rfl⟩) ?_)
    rw [List.filter_nil,List.filter_eq_nil_iff]
    exact fun p hp => by simpa using v X c p hp
  next => rfl

/-- The bare form on a span without nodes and visible markers; tests are at most one. -/
theorem spanV_bare (hΦ : FHG.PotOkM ε Φ) {f : Finset Cell → FHG.Marks}
    {τ : ℕ → PA.KT d → List Timed → ℝ≥0∞} (P : Params) (i u : ℕ)
    (one : ∀ j, i ≤ j → j < i+u → ∀ m l, τ j m l ≤ 1)
    (none : between (seamAt a d δ i) (seamAt a d δ (i+u)) N = [])
    (v : ∀ X, contained d (level a d i+1) (level a d (i+u)) X →
      ∀ p ∈ f X, (p.1,⌊p.2⌋) ∉ X) :
    spanV P (marked Φ f) d a δ N τ i (i+u) ≤
      ∑ m, ∑ m', openOffset P Φ d (a+(i:ℤ)*d) (u*d) δ m m' := by
  have e : level a d (i+u) = level a d i+((u*d:ℕ):ℤ) := by unfold level; push_cast; ring
  unfold spanV
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => ?_
  rw [none]
  unfold loadedW openOffset
  change _ ≤ J (offset (level a d i) δ) (offset (level a d i+((u*d:ℕ):ℤ)) δ)
    (sampleOffset P Φ d (level a d i) (level a d i+((u*d:ℕ):ℤ)) δ m m')
  rw [← e]
  refine J_le Set.countable_empty fun n ts ev t _ => ?_
  rw [ms_list]
  have q := srt_ofFn ev t.1
  refine (loadedS_list q).le.trans (le_trans ?_ (sampleOffset_list q).ge)
  have s : slabT d [] (lst ts ev) = acts d (lst ts ev) :=
    chron_id ((acts_strict d q).imp fun h => h.le)
  change loaded _ _ _ _ _ _ _ _ _ _ (lst ts ev) ≤ densityOffset _ _ _ _ _ _ _ _ (lst ts ev)
  unfold loaded densityOffset
  rw [s]
  split
  · unfold priceOffset
    rw [marked_energy hΦ v]
    refine mul_le_of_le_one_right' (Finset.prod_le_one' fun j hj => ?_)
    have r := Finset.mem_Ico.mp hj
    exact one j r.1 r.2 _ _
  · exact le_rfl

#print axioms spanLoad_meas
#print axioms spanV_cut
#print axioms spanV_bare
end FH.P84A
