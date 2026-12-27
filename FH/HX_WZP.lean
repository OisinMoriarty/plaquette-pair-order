/-
FH.HX_WZP: opening a torus, one history (Lemma B.7(2) with one box and the two seams of the torus): the moves across the seams become two half-actions; the history of the box shows at every site what the torus history shows;
the potential of the torus differs from the open one by at most `ε₀(2·boundary cells + 64)`. No axioms, no `sorry`.
-/
import FH.HX_WZN
import FH.R4_Refl5
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FHG FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
/-- the event leaves the fundamental domain -/
def Wr (d : ℕ) (e : FreeEvent) : Prop := ∃ u ∈ e.units, u.x ∉ (tbox d 1).sites
def hvT (d : ℕ) (y : Ev) : List Action := match y.2 with
  | .move x h a b a' b' => [⟨y.1, ⟨x, a, a'⟩, if h then .x1hi else .x2hi, (0, 0), .half⟩, ⟨y.1, ⟨redT d (FH.nbr x h), b, b'⟩, if h then .x1lo else .x2lo, (0, 0), .half⟩]
  | .pin .. => []
def recT (d : ℕ) (w : Word) (L : List Ev) : Record := ⟨w, w, L.flatMap (hvT d)⟩
def rawT (d : ℕ) (L Ml : List Ev) : List Timed := (L.flatMap (hvT d)).map toT ++ Ml.map tmE
section one
variable {d : ℕ} {L Ml : List Ev}
theorem wr_move {e : FreeEvent} (h : okT d e) (hw : Wr d e) : ∃ x o a b a' b', e = .move x o a b a' b' ∧ x ∈ (tbox d 1).sites ∧ FH.nbr x o ∉ (tbox d 1).sites := by
  obtain ⟨u, hu, hx⟩ := hw
  cases e with
  | pin x a a' => rw [show u = ⟨x, a, a'⟩ by simpa [FreeEvent.units] using hu] at hx; exact absurd h.1 hx
  | move x o a b a' b' =>
    simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact absurd h.1 hx
    · exact ⟨x, o, a, b, a', b', rfl, h.1, hx⟩
theorem mem_hvT {y : Ev} (h : okT d y.2) (hw : Wr d y.2) (a : Action) : a ∈ hvT d y → a.t = y.1 ∧ ∃ u ∈ y.2.units, a.u = ⟨redT d u.x, u.a, u.a'⟩ := by
  obtain ⟨t, e⟩ := y
  obtain ⟨x, o, a1, b, a', b', he, hx, -⟩ := wr_move h hw
  dsimp only at he; subst he
  intro ha
  simp only [hvT, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨rfl, ⟨x, a1, a'⟩, by simp [FreeEvent.units], by simp only [bx_red hx]⟩
  · exact ⟨rfl, ⟨FH.nbr x o, b, b'⟩, by simp [FreeEvent.units], rfl⟩
theorem hvT_mem {y : Ev} (h : okT d y.2) (hw : Wr d y.2) {u : Unit1} (hu : u ∈ y.2.units) : ∃ a ∈ hvT d y, a.t = y.1 ∧ a.u = ⟨redT d u.x, u.a, u.a'⟩ := by
  obtain ⟨t, e⟩ := y
  obtain ⟨x, o, a1, b, a', b', he, hx, -⟩ := wr_move h hw
  dsimp only at he; subst he
  simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨_, by unfold hvT; exact List.mem_cons_self, rfl, by simp only [bx_red hx]⟩
  · exact ⟨_, by unfold hvT; exact List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
theorem pin_wr {e : FreeEvent} (h : okT d e) (hw : Wr d e) : e.isPin = false := by obtain ⟨x, o, a, b, a', b', rfl, -⟩ := wr_move h hw; rfl
variable (hok : ∀ y ∈ L ++ Ml, okT d y.2) (hL : ∀ y ∈ L, Wr d y.2) (hM : ∀ y ∈ Ml, ¬ Wr d y.2)
include hok hL hM
theorem mem_rawT (x : Site) (q : FH.R4.En) : q ∈ TV (rawT d L Ml) x ↔ ∃ y ∈ L ++ Ml, ∃ u ∈ y.2.units, redT d u.x = x ∧ q = (y.1, u.a, u.a', y.2.isPin) := by
  rw [mem_TV]
  constructor
  · rintro ⟨a, ha, u, hu, hx, rfl⟩
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨y, hy, hc⟩ := List.mem_flatMap.1 hc
      have o := hok y (List.mem_append_left _ hy)
      obtain ⟨h1, v, hv, h2⟩ := mem_hvT o (hL y hy) c hc
      have hu : u = c.u := by simpa [toT] using hu
      subst hu
      refine ⟨y, List.mem_append_left _ hy, v, hv, by rw [← hx, h2], ?_⟩
      rw [pin_wr o (hL y hy), h2, ← h1]; rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      refine ⟨y, List.mem_append_right _ hy, u, hu, ?_, rfl⟩
      have : u.x ∈ (tbox d 1).sites := by by_contra hc; exact hM y hy ⟨u, hu, hc⟩
      rw [bx_red this]; exact hx
  · rintro ⟨y, hy, u, hu, hx, rfl⟩
    rcases List.mem_append.1 hy with h | h
    · have o := hok y hy
      obtain ⟨a, ha, h1, h2⟩ := hvT_mem o (hL y h) hu
      refine ⟨toT a, List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨y, h, ha⟩)), a.u, by simp [toT], by rw [h2]; exact hx, ?_⟩
      rw [pin_wr o (hL y h), h2]; simp [toT, h1]
    · refine ⟨tmE y, List.mem_append_right _ (List.mem_map_of_mem h), u, hu, ?_, rfl⟩
      have : u.x ∈ (tbox d 1).sites := by by_contra hc; exact hM y h ⟨u, hu, hc⟩
      rw [← hx, bx_red this]
theorem one_rawT (hd : 2 ≤ d) (x : Site) : FH.R4.One (rawT d L Ml) x := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
    exact (List.length_filter_le _ _).trans (by simp [toT])
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    have := unit_one hd y.2 id (fun u v h => by rw [show u.x = v.x from h]) x
    rwa [List.map_id] at this
theorem dst_rawT (hd : 2 ≤ d) (nd : (L ++ Ml).Pairwise fun y z => y.1 ≠ z.1) (x : Site) : FH.R4.Dst (rawT d L Ml) x := by
  obtain ⟨n1, n2, n3⟩ := List.pairwise_append.1 nd
  unfold FH.R4.Dst rawT
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map, List.pairwise_flatMap]
  refine ⟨⟨fun y hy => ?_, n1.imp_of_mem fun {y z} hy hz h a ha b hb _ _ => ?_⟩, n2.imp fun h _ _ => h, fun a ha b hb _ _ => ?_⟩
  · obtain ⟨t, e⟩ := y
    obtain ⟨x', o, a1, b, a', b', he, hx, -⟩ := wr_move (hok _ (List.mem_append_left _ hy)) (hL _ hy)
    dsimp only at he; subst he
    unfold hvT; dsimp only
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.1 hc]
    rintro ⟨u, hu, hx1⟩ ⟨v, hv, hx2⟩ -
    rw [show u = ⟨x', a1, a'⟩ by simpa [toT] using hu] at hx1
    rw [show v = ⟨redT d (FH.nbr x' o), b, b'⟩ by simpa [toT] using hv] at hx2
    exact nbr_red hd x' o (by rw [bx_red hx]; exact hx1.trans hx2.symm)
  · show a.t ≠ b.t
    rw [(mem_hvT (hok y (List.mem_append_left _ hy)) (hL y hy) a ha).1, (mem_hvT (hok z (List.mem_append_left _ hz)) (hL z hz) b hb).1]; exact h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, hy, hc⟩ := List.mem_flatMap.1 hc
    show c.t ≠ z.1
    rw [(mem_hvT (hok y (List.mem_append_left _ hy)) (hL y hy) c hc).1]; exact n3 y hy z hz
end one
section hist
variable {d n : ℕ} (hd : 2 ≤ d) {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt d d w ts ev) {L Ml : List Ev} (hp : (L ++ Ml).Perm (lst ts ev)) (hL : ∀ y ∈ L, Wr d y.2) (hM : ∀ y ∈ Ml, ¬ Wr d y.2)
include D hp in
theorem ok_all : ∀ y ∈ L ++ Ml, okT d y.2 := fun y hy => lst_forall (p := fun y => okT d y.2).2 D.ok y (hp.mem_iff.1 hy)
include D hp in
theorem nd_all : (L ++ Ml).Pairwise fun y z => y.1 ≠ z.1 := hp.symm.pairwise ((srt_ofFn ev D.mono).imp fun h => h.ne) fun h => h.symm
include hd D hp hL hM
/-- **the box history shows at each site what the torus history shows** -/
theorem tv_eq (x : Site) : TV (chron (rawT d L Ml)) x = TV (FH.R4.bT d ts ev) x := by
  have ok := ok_all D hp
  refine (srt_chron (one_rawT ok hL hM hd x) (dst_rawT ok hL hM hd (nd_all D hp) x)).eq (srt_bT hd D.mono x) fun q => ?_
  rw [mem_TV_chron, mem_rawT ok hL hM, mem_TV]
  constructor
  · rintro ⟨y, hy, u, hu, hx, rfl⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (hp.mem_iff.1 hy)
    exact ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, _, List.mem_map_of_mem hu, hx, rfl⟩
  · rintro ⟨a, ha, u, hu, hx, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨(ts i, ev i), hp.mem_iff.2 ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩), v, hv, hx, rfl⟩
theorem nice_bx : Nice ⟨w, chron (rawT d L Ml)⟩ := by
  have ok := ok_all D hp
  refine ⟨fun x a ha => one_rawT ok hL hM hd x a ((chron_perm _).mem_iff.1 ha), fun x => (chron_perm _).symm.pairwise (dst_rawT ok hL hM hd (nd_all D hp) x) fun h u v => (h v u).symm, fun x => ?_, fun x => ⟨w x, ?_⟩⟩
  · show FH.R4.Srt (TV (chron _) x); rw [tv_eq hd D hp hL hM]; exact srt_bT hd D.mono x
  · show chain (TV (chron _) x) _ = _; rw [tv_eq hd D hp hL hM]; exact D.run x
theorem run_bx : run (chron (rawT d L Ml)) w = some w := (run_iff _ _ _).2 fun x => by rw [tv_eq hd D hp hL hM]; exact D.run x
theorem word_bx (t : ℝ) (x : Site) : some (wordAt w (chron (rawT d L Ml)) t x) = chain ((TV (FH.R4.bT d ts ev) x).filter fun q => decide (q.1 ≤ t)) (w x) := by
  have n := nice_bx hd D hp hL hM
  have c := TV_chron (n.one x) (n.dst x) (n.srt x)
  have := wordAt_site n.one n.dst (fun x => by rw [TV_chron (n.one x) (n.dst x) (n.srt x)]; exact n.rn x) t x
  dsimp only at this c; rw [c, tv_eq hd D hp hL hM] at this; exact this
theorem occ_bx : occupation (tbox d d) w (chron (rawT d L Ml)) = (FH.P.TH d d w ts ev).occ := by
  unfold occupation THist.occ
  rw [acts_bT _ D.mono]
  have e : (tbox d d).t1 = (d : ℝ) := by simp [tbox, Box.t1, show 0 < d by omega]
  rw [e]
  show ∫ t in (0:ℝ)..d, _ = ∫ t in (0:ℝ)..d, _
  congr 1; funext t; congr 1; unfold count
  refine Finset.sum_congr rfl fun x _ => ?_
  have a := word_bx hd D hp hL hM t x
  have o : ∀ x, FH.R4.One (FH.R4.bT d ts ev) x := fun x a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact unit_one hd _ _ (fun u v h => h) x
  have s : ∀ x, FH.R4.Dst (FH.R4.bT d ts ev) x := fun x => List.pairwise_ofFn.2 fun i j h _ _ => (D.mono h).ne
  have b := wordAt_site o s (fun x => by rw [chron_bT D.mono]; exact ⟨_, D.run x⟩) t x
  rw [chron_bT D.mono] at b
  rw [Option.some.inj (a.trans b.symm)]; rfl
/-- **the lift agrees with the box history strictly inside** -/
theorem agree_bx {X : Finset Cell} (hX : Str (tbox d d) X) : AgreeOn X (liftH d d w (FH.R4.b0 ts ev)) ⟨w, chron (rawT d L Ml)⟩ := by
  classical
  have n1 := nice_lift hd D
  have n2 := nice_bx hd D hp hL hM
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  intro z hz
  obtain ⟨h1, h2⟩ := hX z hz
  have h1 : z.1 ∈ (tbox d 1).sites := h1
  have h2 : ∀ t ∈ cellTime z.2, 0 < t ∧ t < d := fun t ht => by have := h2 t ht; simpa [tbox, Box.t1, show 0 < d by omega] using this
  have hr := bx_red h1
  have hw : winS d z.1 := by have := (mem_bx (d := d) z.1).1 h1; unfold winS; omega
  set x := z.1 with hx
  set T := TV (FH.R4.bT d ts ev) x with hT
  have sT : FH.R4.Srt T := srt_bT hd D.mono x
  have mT : ∀ q, q ∈ T ↔ ∃ i, Has d (ev i) x q.2.1 q.2.2.1 ∧ q.1 = ts i ∧ q.2.2.2 = (ev i).isPin := fun q => by rw [hT, ← mem_TVb x q, hr]
  have mL : ∀ q, q ∈ TV (liftH d d w (FH.R4.b0 ts ev)).acts x ↔ ∃ k : ℤ, (-2 ≤ k ∧ k ≤ 2) ∧ ∃ i, Has d (ev i) x q.2.1 q.2.2.1 ∧ q.1 = ts i + k * d ∧ q.2.2.2 = (ev i).isPin := fun q => by
    rw [liftH_eq]; show q ∈ TV (chron _) x ↔ _
    rw [mem_TV_chron, mem_TVraw (by omega) D.ok]; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  have kk : ∀ {k : ℤ} {i : Fin n} {t : ℝ}, ts i + k * d ≤ t → t < d → k ≤ 0 := fun {k i t} h h' => by
    by_contra hc
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have := (D.rng i).1; nlinarith
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨t0, t1⟩ := h2 t ht
    have b := word_bx hd D hp hL hM t x
    have c := TV_chron (n1.one x) (n1.dst x) (n1.srt x)
    have a := wordAt_site n1.one n1.dst (fun x => by rw [TV_chron (n1.one x) (n1.dst x) (n1.srt x)]; exact n1.rn x) t x
    rw [c] at a
    have e : (TV (liftH d d w (FH.R4.b0 ts ev)).acts x).filter (fun q => decide (q.1 ≤ t)) = (([-2, -1] : List ℤ).flatMap fun k => T.map (shE d k)) ++ T.filter fun q => decide (q.1 ≤ t) := by
      refine FH.R4.Srt.eq ((n1.srt x).filter _) ?_ fun q => ?_
      · unfold FH.R4.Srt; rw [List.pairwise_append, List.pairwise_flatMap]
        refine ⟨⟨fun k _ => ?_, ?_⟩, sT.filter _, fun q hq q' hq' => ?_⟩
        · rw [List.pairwise_map]; exact sT.imp fun h => by simpa [shE] using h
        · refine List.pairwise_cons.2 ⟨fun k' hk' q hq q' hq' => ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton.1 hk'] at hq'
          obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hq
          obtain ⟨p', hp'', rfl⟩ := List.mem_map.1 hq'
          obtain ⟨i, -, h, -⟩ := (mT p).1 hp'
          obtain ⟨i', -, h', -⟩ := (mT p').1 hp''
          have a := D.rng i; have b := D.rng i'
          simp only [shE]; rw [h, h']; push_cast; linarith [a.2, b.1]
        · obtain ⟨k, hk, hq⟩ := List.mem_flatMap.1 hq
          obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hq
          obtain ⟨i, -, h, -⟩ := (mT p).1 hp'
          obtain ⟨i', -, h', -⟩ := (mT q').1 (List.mem_of_mem_filter hq')
          have a := D.rng i; have b := D.rng i'
          have : (k:ℝ) ≤ -1 := by simp at hk; rcases hk with rfl | rfl <;> norm_num
          simp only [shE]; rw [h, h']; nlinarith [a.2, b.1]
      · rw [List.mem_filter, mL, List.mem_append, List.mem_flatMap, List.mem_filter, mT]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨⟨k, hk, i, h3, h4, h5⟩, h6⟩
          have := kk (by rw [← h4]; exact h6) t1
          by_cases h0 : k = 0
          · subst h0; exact Or.inr ⟨⟨i, h3, by simpa using h4, h5⟩, h6⟩
          · exact Or.inl ⟨k, by simp; omega, List.mem_map.2 ⟨(ts i, q.2), (mT _).2 ⟨i, h3, rfl, h5⟩, Prod.ext h4.symm rfl⟩⟩
        · rintro (⟨k, hk, h⟩ | ⟨⟨i, h3, h4, h5⟩, h6⟩)
          · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 h
            obtain ⟨i, h3, h4, h5⟩ := (mT p).1 hp'
            have a := D.rng i
            have : (k:ℝ) ≤ -1 := by simp at hk; rcases hk with rfl | rfl <;> norm_num
            exact ⟨⟨k, by simp at hk; omega, i, h3, by simp only [shE]; rw [h4], h5⟩, by simp only [shE]; rw [h4]; nlinarith [a.2]⟩
          · exact ⟨⟨0, by omega, i, h3, by simpa using h4, h5⟩, h6⟩
    rw [e, chain_append, show chain _ ((liftH d d w (FH.R4.b0 ts ev)).w x) = some (w x) from chain_rep (D.run x) _, Option.bind_some] at a
    exact Option.some.inj (a.trans b.symm)
  · have a := list_TV (n1.one x) (cellTime z.2)
    have b := list_TV (n2.one x) (cellTime z.2)
    have e : (TV (liftH d d w (FH.R4.b0 ts ev)).acts x).filter (fun q => decide (q.1 ∈ cellTime z.2)) = (TV (chron (rawT d L Ml)) x).filter fun q => decide (q.1 ∈ cellTime z.2) := by
      rw [tv_eq hd D hp hL hM]
      refine FH.R4.Srt.eq ((n1.srt x).filter _) (sT.filter _) fun q => ?_
      rw [List.mem_filter, List.mem_filter, mL, mT]
      simp only [decide_eq_true_eq]
      refine and_congr_left fun h6 => ?_
      constructor
      · rintro ⟨k, hk, i, h3, h4, h5⟩
        have r := h2 _ h6
        have k1 := kk (le_of_eq h4.symm) r.2
        have : k = 0 := by
          by_contra hc
          have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          have := (D.rng i).2; rw [h4] at r; nlinarith [r.1]
        subst this; exact ⟨i, h3, by simpa using h4, h5⟩
      · rintro ⟨i, h3, h4, h5⟩; exact ⟨0, by omega, i, h3, by simpa using h4, h5⟩
    rw [e] at a
    refine Eq.trans ?_ ((a.trans b.symm).trans ?_) <;> congr!
end hist
end FH.HX.Cu
#print axioms FH.HX.Cu.occ_bx
#print axioms FH.HX.Cu.agree_bx
