/-
FH.DT_Agree. A lift of a torus history agrees, strictly in the interior, with the unperturbed cut history transported by any period vector that keeps the observed sites inside the finite lift. This also handles a temporal shift by minus one period.
-/
import FH.DT_Lift
import FH.DT_In
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal

theorem list_ex (l : List Ev) : ∃ n : ℕ, ∃ ts : Fin n → ℝ, ∃ ev : Fin n → FreeEvent, l = lst ts ev := by
  exact ⟨l.length,fun i => (l.get i).1,fun i => (l.get i).2,(List.ofFn_get l).symm⟩

theorem as_cfg {m : ℕ} {y : Site × ℝ} (y0 : 0 ≤ y.2) (y1 : y.2 < m) {h : THist} (R : RegT m y h) :
    ∃ n k l : ℕ, ∃ (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (s : Fin k → ℝ) (e : Fin k → FreeEvent) (t : Fin l → ℝ) (f : Fin l → FreeEvent),
      h = tH h.1 ts ev ∧ Cfg0 m y ts ev s e t f := by
  classical
  let p : Ev → Bool := fun z => decide (Crs m y.1 z.2)
  obtain ⟨n,ts,ev,h1⟩ := list_ex h.2
  obtain ⟨k,s,e,h2⟩ := list_ex (h.2.filter p)
  obtain ⟨l,t,f,h3⟩ := list_ex (h.2.filter fun z => !(p z))
  have h4 := List.filter_append_perm p h.2
  rw [h2,h3,h1] at h4
  have ex : ∀ i, (ts i,ev i) ∈ h.2 := fun i => h1.symm ▸ (List.mem_ofFn' _ _).2 ⟨i,rfl⟩
  refine ⟨n,k,l,ts,ev,s,e,t,f,Prod.ext rfl h1,y0,y1,?_,fun i => R.rng _ (ex i),fun i => R.ne _ (ex i),fun i => R.mv _ (ex i),?_,?_,h4,?_,?_,fun _ => le_rfl,fun _ => by simp,fun _ => by simp,fun _ _ _ => by simp⟩
  · have H := R.srt; rw [h1] at H
    exact fun i j hij => List.pairwise_ofFn.1 H hij
  · have H := R.srt.filter p; rw [h2] at H
    exact fun i j hij => List.pairwise_ofFn.1 H hij
  · have H := R.srt.filter fun z => !(p z); rw [h3] at H
    exact fun i j hij => List.pairwise_ofFn.1 H hij
  · intro j
    have h : (s j,e j) ∈ h.2.filter p := by rw [h2]; exact (List.mem_ofFn' _ _).2 ⟨j,rfl⟩
    exact of_decide_eq_true (List.mem_filter.1 h).2
  · intro j
    have h : (t j,f j) ∈ h.2.filter fun z => !(p z) := by rw [h3]; exact (List.mem_ofFn' _ _).2 ⟨j,rfl⟩
    simpa [p] using (List.mem_filter.1 h).2

open FH.R3 in
theorem tv_sh (e : Site ≃ Site) (j : ℤ) (l : List Timed) (x : Site) :
    TV (l.map (R3.tmap e j)) (e x) = (TV l x).map (fun q => (q.1 + (j : ℝ), q.2)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have k : ∀ (a : Timed) l x, TV (a :: l) x = UV x a ++ TV l x := fun _ _ _ => rfl
    rw [List.map_cons,k,k,ih,List.map_append]
    congr 1
    unfold UV tmap; dsimp only
    rw [filt_map,List.map_map,List.map_map]
    rfl

structure Period (m : ℕ) (p a : Site) (j : ℤ) : Prop where
  time : j = 0 ∨ j = -(m : ℤ)
  red : ∀ x, FHG.redT m (tr a x) = FHG.redT m x
  win : ∀ x ∈ bxS m p, FHG.winS m (tr a x)
  e1 : Even a.1
  e2 : Even a.2

theorem shift_time {m : ℕ} {j : ℤ} (hj : j = 0 ∨ j = -(m : ℤ)) :
    ∃ k : ℤ, -1 ≤ k ∧ k ≤ 0 ∧ (j : ℝ) = k * (m : ℝ) := by
  rcases hj with rfl | rfl
  · exact ⟨0,by norm_num,le_rfl,by simp⟩
  · exact ⟨-1,le_rfl,by norm_num,by simp⟩

theorem rr_shift {m : ℕ} {j : ℤ} {v t r : ℝ} (hj : j = 0 ∨ j = -(m : ℤ)) (v0 : 0 ≤ v) (v1 : v < m)
    (t0 : 0 < t) (t1 : t < m) (rv : v < r ∧ r < v + m) :
    r = rr m v t ↔ ∃ k : ℤ, (-2 ≤ k ∧ k ≤ 2) ∧ r + j = t + k * (m : ℝ) := by
  obtain ⟨i,i1,i2,hi⟩ := shift_time hj
  have m0 : (0 : ℝ) < m := v0.trans_lt v1
  rw [hi]
  constructor
  · intro h; rw [h]; unfold rr; split_ifs with h
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨i+1,by omega,by push_cast; ring⟩
  · rintro ⟨k,_,h⟩
    have k1 : i ≤ k := by
      by_contra hn
      have : (k : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : k + 1 ≤ i)
      linarith [rv.1,mul_le_mul_of_nonneg_right this m0.le]
    have k2 : k ≤ i + 1 := by
      by_contra hn
      have : (i : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : i + 2 ≤ k)
      linarith [rv.2,mul_le_mul_of_nonneg_right this m0.le]
    rcases (by omega : k = i ∨ k = i + 1) with rfl | h'
    · unfold rr; rw [if_pos (by linarith [rv.1])]; linarith
    · rw [h'] at h; push_cast at h
      unfold rr; rw [if_neg (by linarith [rv.2])]; linarith

section
variable {m n k l : ℕ} (hm : 2 ≤ m) {y : Site × ℝ} {w : Word}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e : Fin k → FreeEvent} {t : Fin l → ℝ} {f : Fin l → FreeEvent}
  (C : Cfg0 m y ts ev s e t f) (run0 : run (bT m ts ev) w = some w)
  {a : Site} {j : ℤ} (P : Period m y.1 a j)
include hm C run0
theorem Cfg.word0 {x : Site} (hx : x ∈ bxS m y.1) {r : ℝ} (hr : y.2 < r ∧ r < y.2 + m) :
    let H := boxH m y (tH w ts ev)
    wordAt H.w H.acts r x = wordAt (wp m w) (bT m ts ev) (if r < m then r else r - m) (FHG.redT m x) := by
  have D := dt_of (by omega) C.mono C.rng C.mv run0
  have B := C.bx0 hm w
  have u := bx_word hm D B C.ne (fun i i' _ h => h) (fun x _ => cutWord_eq hm C.mono C.mv run0 C.y0 C.y1 x) C.y0 C.y1 hx hr (fun _ => Iff.rfl)
  have eq : chron (boxH m y (tH w ts ev)).acts = (boxH m y (tH w ts ev)).acts := List.mergeSort_of_sorted ((chron_le _).imp fun h => by simpa using h)
  rw [eq] at u
  exact u

include P
theorem Cfg.word_sh {x : Site} (hx : x ∈ bxS m y.1) {r : ℝ} (hr : y.2 < r ∧ r < y.2 + m) :
    let H := (boxH m y (tH w ts ev)).shift a j
    wordAt H.w H.acts (r + j) (tr a x) =
      wordAt (wp m w) (FHG.liftH m m (wp m w) (b0 ts ev)).acts (r + j) (tr a x) := by
  have D := dt_of (by omega) C.mono C.rng C.mv run0
  obtain ⟨i,i1,i2,hi⟩ := shift_time P.time
  refine (R3.wordAt_map (tr a) j _ r x).trans ((C.word0 hm run0 hx hr).trans ?_)
  have h0 : 0 ≤ r := C.y0.trans hr.1.le
  by_cases h : r < m
  · have q := tv_word hm D (P.win x hx) h0 h (j := i) (by omega)
    rwa [if_pos h, hi, ← P.red x, eq_comm]
  · have q := tv_word hm D (P.win x hx) (show 0 ≤ r - m by linarith) (show r - m < m by linarith [hr.2,C.y1]) (j := i + 1) (by omega)
    rw [show r - m + ((i + 1 : ℤ) : ℝ) * m = r + j by push_cast; rw [hi]; ring,P.red x] at q
    rw [if_neg h]
    exact q.symm

theorem Cfg.tv_iff {x : Site} (hx : x ∈ bxS m y.1) {q : En} (hr : y.2 < q.1 - j ∧ q.1 - j < y.2 + m) :
    q ∈ TV ((boxH m y (tH w ts ev)).shift a j).acts (tr a x) ↔
      q ∈ TV (FHG.liftH m m (wp m w) (b0 ts ev)).acts (tr a x) := by
  change q ∈ TV ((boxH m y (tH w ts ev)).acts.map (R3.tmap (tr a) j)) (tr a x) ↔ _
  rw [tv_sh, List.mem_map, liftH_eq]
  show _ ↔ q ∈ TV (chron _) (tr a x)
  rw [mem_TV_chron,mem_TVraw (by omega) (fun i => (C.mv i).okT),and_iff_right (P.win x hx)]
  have B := C.bx0 hm w
  have h : ∀ i, q.1 - j = rr m y.2 (ts i) ↔ ∃ d : ℤ, (-2 ≤ d ∧ d ≤ 2) ∧ q.1 = ts i + d * (m : ℝ) := fun i => by
    have hh := rr_shift P.time C.y0 C.y1 (C.rng i).1 (C.rng i).2 hr
    rwa [sub_add_cancel] at hh
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨-,i,hi,ht,hp⟩ := (B.mem _ _).1 hp
    have s : p.2 = q.2 := by have h := congrArg Prod.snd e; exact h
    have u : p.1 + j = q.1 := congrArg Prod.fst e
    obtain ⟨d,hd,hq⟩ := (h i).1 (by linarith)
    exact ⟨d,hd,i,(has_red (P.red x) _ _).2 (by rw [← s]; exact hi),hq,by rw [← s]; exact hp⟩
  · rintro ⟨d,hd,i,hi,hq,hp⟩
    have he := (h i).2 ⟨d,hd,hq⟩
    exact ⟨(q.1 - (j : ℝ),q.2), (B.mem _ _).2 ⟨hx,i,(has_red (P.red x) _ _).1 hi,he,hp⟩,
      Prod.ext (sub_add_cancel _ _) rfl⟩

theorem Cfg.agree_sh {hm0 : 0 < m} {X : Finset Cell} (hs : Str (cutBox m hm0 y) X) :
    AgreeOn (shiftCells a j X) ((boxH m y (tH w ts ev)).shift a j) (FHG.liftH m m (wp m w) (b0 ts ev)) := by
  classical
  have D := dt_of (by omega) C.mono C.rng C.mv run0
  have n1 := nice_lift hm D
  set H := boxH m y (tH w ts ev)
  have B := C.bx0 hm w
  intro z' hz'
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hz'
  have hx : z.1 ∈ bxS m y.1 := (hs z hz).1
  have htime : ∀ r ∈ cellTime (z.2 + j), y.2 < r - j ∧ r - j < y.2 + m := by
    intro r hr
    have hl := hr.1; have hu := hr.2; push_cast at hl hu
    exact (hs z hz).2 (r - j) ⟨by linarith,by linarith⟩
  constructor
  · intro r hr
    have h := C.word_sh hm run0 P hx (htime r hr)
    dsimp only at h
    rw [sub_add_cancel] at h
    exact h
  · have sh1 : One (H.shift a j).acts (tr a z.1) := by
      intro b hb
      obtain ⟨b,hb0,rfl⟩ := List.mem_map.1 hb
      change ((b.us.map (R3.umap (tr a))).filter _).length ≤ 1
      rw [filt_map,List.length_map]
      exact B.one z.1 b hb0
    have sh2 : FH.R4.Srt (TV (H.shift a j).acts (tr a z.1)) := by
      change FH.R4.Srt (TV (H.acts.map (R3.tmap (tr a) j)) (tr a z.1))
      rw [tv_sh]
      have so : FH.R4.Srt (TV H.acts z.1) := by
        have h := srt_chron (B.one z.1) (B.dst z.1)
        have eq : chron (boxH m y (tH w ts ev)).acts = (boxH m y (tH w ts ev)).acts := List.mergeSort_of_sorted ((chron_le _).imp fun h => by simpa using h)
        rw [eq] at h; exact h
      unfold FH.R4.Srt
      rw [List.pairwise_map]
      exact so.imp fun h => add_lt_add_right h (j : ℝ)
    have eq : (TV (H.shift a j).acts (tr a z.1)).filter (fun q => decide (q.1 ∈ cellTime (z.2 + j))) =
        (TV (FHG.liftH m m (wp m w) (b0 ts ev)).acts (tr a z.1)).filter fun q => decide (q.1 ∈ cellTime (z.2 + j)) := by
      refine FH.R4.Srt.eq (sh2.filter _) ((n1.srt _).filter _) fun q => ?_
      rw [List.mem_filter,List.mem_filter]
      simp only [decide_eq_true_eq]
      exact and_congr_left fun hr => C.tv_iff hm run0 P hx (htime _ hr)
    have u := list_TV sh1 (cellTime (z.2 + j))
    have v := list_TV (n1.one (tr a z.1)) (cellTime (z.2 + j))
    rw [eq] at u
    refine Eq.trans ?_ ((u.trans v.symm).trans ?_) <;> congr!
end
end FH.DT
#print axioms FH.DT.Cfg.agree_sh
