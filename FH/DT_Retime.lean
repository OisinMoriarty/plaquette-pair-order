/-
Changing move times without changing their order. The action labels and the torus run are preserved.
-/
import FH.DT_Activity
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

open FHG Classical
variable {m n : ℕ} {w : Word} {ts us : Fin n → ℝ} {ev : Fin n → FreeEvent} {T : Finset (Fin n)}

structure Retime (m : ℕ) (ts us : Fin n → ℝ) (T : Finset (Fin n)) : Prop where
  mono : StrictMono us
  rng : ∀ i, 0 < us i ∧ us i < m
  near : ∀ i, |us i - ts i| ≤ 1
  same : ∀ i, i ∉ T → us i = ts i

theorem run_units_eq {l l' : List Timed} (h : l.map Timed.us = l'.map Timed.us) :
    ∀ w, run l w = run l' w := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons b l' =>
      obtain ⟨e,r⟩ := List.cons.inj h
      intro w
      rw [run,run,e,funext (ih r)]

theorem run_bT_time (w : Word) (ts us : Fin n → ℝ) (ev : Fin n → FreeEvent) (m : ℕ) :
    run (bT m ts ev) w = run (bT m us ev) w := by
  refine run_units_eq ?_ _
  rw [bT,bT,List.map_ofFn,List.map_ofFn]
  rfl

theorem Retime.dt (r : Retime m ts us T) (hm : 0 < m) (ht : ∀ i, Mv m (ev i))
    (run0 : run (bT m ts ev) w = some w) : Dt m m (wp m w) us ev :=
  dt_of hm r.mono r.rng ht ((run_bT_time w us ts ev m).trans run0)

def rtTime (m : ℕ) (ts us : Fin n → ℝ) (t : ℝ) : ℝ :=
  if h : ∃ p : Fin n × ℤ, t = ts p.1 + p.2 * m then us h.choose.1 + h.choose.2 * m else t

theorem period_lt {t t' : ℝ} (h : t < m) (h' : 0 < t') {k k' : ℤ} (hk : k < k') :
    t + k * (m:ℝ) < t' + k' * (m:ℝ) := by
  have a : (k:ℝ) + 1 ≤ k' := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) m)]

variable (r : Retime m ts us T) (D : Dt m m w ts ev)
include D

theorem rt_eq (u : Fin n → ℝ) (i : Fin n) (k : ℤ) :
    rtTime m ts u (ts i + k*m) = u i + k*m := by
  have h : ∃ p : Fin n × ℤ, ts i + k*m = ts p.1 + p.2 * m := ⟨(i,k),rfl⟩
  rw [rtTime,dif_pos h]
  obtain ⟨i',k',e⟩ : ∃ i' k', h.choose = (i',k') := ⟨_,_,rfl⟩
  have eq := h.choose_spec
  rw [e] at eq ⊢
  dsimp only at eq ⊢
  rcases lt_trichotomy k k' with a|rfl|a
  · exact absurd eq (period_lt (D.rng i).2 (D.rng i').1 a).ne
  · rw [D.mono.injective (add_right_cancel eq)]
  · exact absurd eq (period_lt (D.rng i').2 (D.rng i).1 a).ne'

include r
theorem rt_ord (i i' : Fin n) (k k' : ℤ) (h : ts i + (k:ℝ)*m < ts i' + (k':ℝ)*m) :
    us i + (k:ℝ)*m < us i' + (k':ℝ)*m := by
  rcases lt_trichotomy k k' with a|rfl|a
  · exact period_lt (r.rng i).2 (r.rng i').1 a
  · exact add_lt_add_right (r.mono (D.mono.lt_iff_lt.1 (lt_of_add_lt_add_right h))) _
  · exact absurd h (period_lt (D.rng i').2 (D.rng i).1 a).not_gt

def rtEn (m : ℕ) (ts us : Fin n → ℝ) (q : En) : En := (rtTime m ts us q.1,q.2)

theorem tv_time (hm : 2 ≤ m) (D' : Dt m m w us ev) (x : Site) :
    TV (liftH m m w (b0 us ev)).acts x =
      (TV (liftH m m w (b0 ts ev)).acts x).map (rtEn m ts us) := by
  have a := (nice_lift hm D).srt x
  have b := (nice_lift hm D').srt x
  have ex : ∀ q ∈ TV (liftH m m w (b0 ts ev)).acts x,
      ∃ (i : Fin n) (k : ℤ), q.1 = ts i + k*m := by
    intro q h
    change q ∈ TV (chron (raw m m ts ev)) x at h
    rw [mem_TV_chron,mem_TVraw (by omega) D.ok] at h
    obtain ⟨-,k,-,i,-,e,-⟩ := h
    exact ⟨i,k,e⟩
  refine b.eq ?_ fun q => ?_
  · unfold FH.R4.Srt
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {q q'} h h' lt => ?_) a
    obtain ⟨i,k,e⟩ := ex q h
    obtain ⟨i',k',e'⟩ := ex q' h'
    simp only [rtEn,e,e',rt_eq D]
    exact rt_ord r D i i' k k' (by rwa [e,e'] at lt)
  · change q ∈ TV (chron (raw m m us ev)) x ↔ q ∈ (TV (chron (raw m m ts ev)) x).map _
    rw [mem_TV_chron,mem_TVraw (by omega) D'.ok,List.mem_map]
    simp only [mem_TV_chron,mem_TVraw (by omega) D.ok]
    constructor
    · rintro ⟨hx,k,hk,i,hi,e,hp⟩
      exact ⟨(ts i + k*m,q.2),⟨hx,k,hk,i,hi,rfl,hp⟩,Prod.ext ((rt_eq D us i k).trans e.symm) rfl⟩
    · rintro ⟨p,⟨hx,k,hk,i,hi,e,hp⟩,rfl⟩
      exact ⟨hx,k,hk,i,hi,by simp only [rtEn,e,rt_eq D],hp⟩

end FH.DT
#print axioms FH.DT.tv_time
