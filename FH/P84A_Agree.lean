/-
The central period agrees on every retained support, including spatial seams and time zero.
-/
import FH.P84A_Closed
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

theorem chart_tv (h : History) (hX : 4*cdiam X < d) {p : Cell} (hp : p ∈ X) :
    TV (localH d X h).acts p.1 = TV h.acts (redT d p.1) := by
  let e := chart d (X.image Prod.fst)
  have k := TV_map e.symm h.acts (e p.1)
  rw [Equiv.symm_apply_apply,show e p.1 = redT d p.1 from chart_on hX hp] at k
  exact k

theorem chart_word (h : History) (hX : 4*cdiam X < d) {p : Cell} (hp : p ∈ X) (t : ℝ) :
    wordAt (localH d X h).w (localH d X h).acts t p.1 = wordAt h.w h.acts t (redT d p.1) := by
  let e := chart d (X.image Prod.fst)
  have k := R3.wordAt_map e.symm 0 h t (e p.1)
  rw [Equiv.symm_apply_apply,show e p.1 = redT d p.1 from chart_on hX hp,
    Int.cast_zero,add_zero] at k
  exact k

theorem cell_time {p : Cell} (h : contained d 0 u X) (hp : p ∈ X)
    {t : ℝ} (ht : t ∈ cellTime p.2) : 0 ≤ t ∧ t < u := by
  obtain ⟨r,s⟩ := h.2.2 p hp
  have k : (0:ℝ) ≤ p.2 := by exact_mod_cast r
  have m : (p.2:ℝ)+1 ≤ u := by exact_mod_cast (show p.2+1 ≤ u by omega)
  exact ⟨k.trans ht.1,ht.2.trans_le m⟩

theorem lift_agree (hd : 2 ≤ d) (D : Dt d u (perW i) ts ev)
    (c : contained d 0 u X) (m : share d X ≠ 0) :
    AgreeOn X (liftH d u (perW i) (b0 ts ev))
      (localH d X ⟨canonicalWord i,bT d ts ev⟩) := by
  let H : History := ⟨canonicalWord i,bT d ts ev⟩
  let K := liftH d u (perW i) (b0 ts ev)
  have kn : Nice K := nice_lift hd D
  have hn : Nice (localH d X H) := nice_map _ (nice_canonical hd D)
  intro p hp
  have wx : winS d p.1 := by
    have k := in_band m c.2.1 hp
    simp only [band,Finset.mem_product,Finset.mem_Ico] at k
    unfold winS
    omega
  refine ⟨fun t ht => ?_,?_⟩
  · obtain ⟨h0,h1⟩ := cell_time c hp ht
    exact (lift_word hd D wx h0 h1).trans (chart_word H c.2.1 hp t).symm
  · have v : (TV K.acts p.1).filter (fun q => decide (q.1 ∈ cellTime p.2)) =
        (TV (localH d X H).acts p.1).filter (fun q => decide (q.1 ∈ cellTime p.2)) := by
      refine R4.Srt.eq ((kn.srt _).filter _) ((hn.srt _).filter _) fun q => ?_
      rw [chart_tv H c.2.1 hp,List.mem_filter,List.mem_filter]
      refine and_congr_left (fun h => ?_)
      obtain ⟨h0,h1⟩ := cell_time c hp (of_decide_eq_true h)
      exact central_entries hd D wx h0 h1
    have l0 := list_TV (kn.one p.1) (cellTime p.2)
    have l1 := list_TV (hn.one p.1) (cellTime p.2)
    rw [v] at l0
    exact l0.trans l1.symm

theorem lift_potential (hd : 2 ≤ d) (D : Dt d u (perW i) ts ev)
    (hΦ : FHG.PotOkM ε Φ) (c : contained d 0 u X) (m : share d X ≠ 0) :
    Φ X (liftH d u (perW i) (b0 ts ev)) [] =
      Φ X (localH d X ⟨canonicalWord i,bT d ts ev⟩) [] :=
  hΦ.reads _ _ _ _ _ (lift_agree hd D c m) rfl

#print axioms chart_tv
#print axioms chart_word
#print axioms lift_agree
#print axioms lift_potential
end FH.P84A
