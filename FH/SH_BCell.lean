/-
  Operation B. A copy of the repeatable cell has a well-formed record
  for any two independent local slot selections. On each spatial axis
  the two outward charges are opposites, also for swap parity.
-/
import FH.SH_BPort
import FH.Sanity
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.QF FH.KG Finset
variable {m : ℕ} {hm : 0 < m} {r : CellRec} {t t' : Fin r.n → ℝ}
  {G : Type*} [AddCommGroup G]

def center (r : CellRec) (i : Fin r.n) : ℝ := (r.ev i).lo + (r.ev i).len / 2
theorem center_mem (g : Geo m hm r) : center r ∈ r.times := by
  intro i
  have := (g.geo i).2.2.2.2.2.2.1
  change _ ∈ (r.ev i).mid
  rw [CutEv.mid, Set.mem_Icc]
  unfold center
  constructor <;> linarith

theorem data_cases {b : Action} (hb : b ∈ (r.data t t').acts) :
    (∃ i, (r.ev i).actHi (t i) = b) ∨ (∃ i, (r.ev i).actLo (t' i) = b) := by
  simpa only [CellRec.data, List.mem_append, List.mem_ofFn, Set.mem_range] using hb

theorem data_half (b : Action) (hb : b ∈ (r.data t t').acts) : b.kind = .half := by
  rcases data_cases hb with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem data_wf (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times) :
    WellFormed (cutBox m hm r.y) (r.data t t') := by
  intro b hb
  have db (i : Fin r.n) : |(r.ev i).a'.n - (r.ev i).a.n| = 1 ∧ |(r.ev i).b'.n - (r.ev i).b.n| = 1 := by
    obtain ⟨hn, -, hdn⟩ := ordMove_conserves _ _ _ _ (g.geo i).2.2.2.2.2.1
    have hs : (r.ev i).b'.n - (r.ev i).b.n = -((r.ev i).a'.n - (r.ev i).a.n) := by omega
    rw [hs, abs_neg]
    rcases hdn with h | h <;> rw [h] <;> norm_num
  rcases data_cases hb with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have e := mid_in g (ht i)
    refine ⟨(g.geo i).1, e.1, e.2, fun _ => ⟨?_, (db i).1⟩, fun _ => ?_⟩
    · simp only [CutEv.actHi, CutEv.fhi]; split_ifs <;> rfl
    · have c := (KG.co g i).1
      by_cases h : (r.ev i).hor = true
      · rw [if_pos h] at c
        simp only [CutEv.actHi, CutEv.fhi, if_pos h]
        exact ⟨rfl, fun _ => c.1⟩
      · rw [if_neg h] at c
        simp only [CutEv.actHi, CutEv.fhi, if_neg h]
        exact ⟨rfl, fun _ => c.1⟩
  · have e := mid_in g (ht' i)
    refine ⟨(g.geo i).2.1, e.1, e.2, fun _ => ⟨?_, (db i).2⟩, fun _ => ?_⟩
    · simp only [CutEv.actLo, CutEv.flo]; split_ifs <;> rfl
    · have c := (KG.co g i).1
      by_cases h : (r.ev i).hor = true
      · rw [if_pos h] at c
        simp only [CutEv.actLo, CutEv.flo, if_pos h]
        exact ⟨rfl, fun _ => c.2.1⟩
      · rw [if_neg h] at c
        simp only [CutEv.actLo, CutEv.flo, if_neg h]
        exact ⟨rfl, fun _ => c.2.1⟩

theorem data_feet (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times) :
    FeetOn (cutBox m hm r.y) (r.data t t') := by
  refine feetOn_of_wf _ (data_wf g ht ht') ?_
  intro b hb
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
  simp [data_half b h1] at h2

/-- Signed displacement on one oriented face. -/
def diff (e : Letter → G) (b : Action) := e b.u.a' - e b.u.a
def charge (e : Letter → G) (m : ℕ) (hm : 0 < m) (r : CellRec) (d : Fin 3) : G :=
  if d = 2 then ∑ x ∈ (cutBox m hm r.y).sites, e (r.w x)
  else ∑ i, if (r.ev i).fhi = fh d then e (r.ev i).a - e (r.ev i).a' else 0

theorem on_root {Q : Box} {l : Record} (hf : FeetOn Q l) (e : Letter → G) (f : Face) :
    onSum Q l (diff e) ⟨f, 0, 0, 0⟩ =
    (l.acts.map fun b => if b.f = f then diff e b else 0).sum := by
  classical
  rw [onSum_eq]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  by_cases h : b.f = f
  · subst f; simp [hf b hb]
  · simp [h]

theorem charge_sum (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times)
    (e : Letter → G) (f : Face) :
    onSum (cutBox m hm r.y) (r.data t t') (diff e) ⟨f, 0, 0, 0⟩ =
      ∑ i, ((if (r.ev i).fhi = f then e (r.ev i).a' - e (r.ev i).a else 0) +
            (if (r.ev i).flo = f then e (r.ev i).b' - e (r.ev i).b else 0)) := by
  rw [on_root (data_feet g ht ht'), CellRec.data]
  simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp_def, sum_add_distrib]
  rfl

theorem charge_hi (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times)
    (e : Letter → G) {d : Fin 3} (hd : d ≠ 2) :
    onSum (cutBox m hm r.y) (r.data t t') (diff e) ⟨fh d, 0, 0, 0⟩ = -charge e m hm r d := by
  rw [charge_sum g ht ht', charge, if_neg hd, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hn : (r.ev i).flo ≠ fh d := by
    fin_cases d <;> simp [CutEv.flo, fh] at hd ⊢ <;> split <;> decide
  rw [if_neg hn, add_zero]
  split_ifs <;> abel

def Conserves (e : Letter → G) : Prop := ∀ a b a' b', ordMove a b a' b' = true →
  e a' + e b' = e a + e b
theorem conserves_Z : Conserves Letter.n := fun a b a' b' h => (ordMove_conserves a b a' b' h).1
theorem conserves_par : Conserves Letter.par := fun a b a' b' h => (ordMove_conserves a b a' b' h).2.1

theorem charge_lo (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times)
    {e : Letter → G} (he : Conserves e) {d : Fin 3} (hd : d ≠ 2) :
    onSum (cutBox m hm r.y) (r.data t t') (diff e) ⟨fl d, 0, 0, 0⟩ = charge e m hm r d := by
  rw [charge_sum g ht ht', charge, if_neg hd]
  refine sum_congr rfl fun i _ => ?_
  have hn : (r.ev i).fhi ≠ fl d := by
    fin_cases d <;> simp [CutEv.fhi, fl] at hd ⊢ <;> split <;> decide
  have hl : (r.ev i).flo = fl d ↔ (r.ev i).fhi = fh d := by
    fin_cases d <;> simp [CutEv.fhi, CutEv.flo, fl, fh] at hd ⊢
  simp only [if_neg hn, zero_add, hl]
  split_ifs
  · have h := he _ _ _ _ (g.geo i).2.2.2.2.2.1
    exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm]; exact h)
  · rfl

#print axioms data_wf
#print axioms charge_hi
#print axioms charge_lo
end FH.QG.SH.B
