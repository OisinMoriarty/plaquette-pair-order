/-
Clock and site coordinates lift without ambiguity on the interior
window. For a station the centre time is its integer coordinate.
-/
import FH.P84S_Bary
import FH.P84S_Chosen
open FH.PA FH.PB
noncomputable section
namespace FH.P84S

variable {n : ℕ} [NeZero n] {t : ℝ}

theorem clock_near (x : Pl n) (h0 : 0 < t) (hn : t < n) :
    |(pos (cellR (J:=n) (x,t))).2.2 - t| ≤ 1/2 := by
  have hu : ⌊t⌋ < n := Int.floor_lt.mpr (by exact_mod_cast hn)
  have e (j : ℤ) (hj : 0 ≤ j ∧ j < n) : ((tj n j:ℕ):ℝ) = j := by
    exact_mod_cast tj_value hj
  by_cases h : Int.fract t = 0
  · have f := sub_eq_zero.mp (show t - (⌊t⌋:ℝ) = 0 from h)
    have k : 0 < ⌊t⌋ := by exact_mod_cast (show (0:ℝ) < ⌊t⌋ by linarith)
    simp only [cellR,h,if_true,pos,e _ (show 0 ≤ ⌊t⌋-1 ∧ ⌊t⌋-1 < n by omega),abs_le]
    push_cast
    constructor <;> linarith
  · have k := Int.floor_nonneg.mpr h0.le
    simp only [cellR,h,if_false,pos,e _ ⟨k,hu⟩,reduceCtorEq,add_zero,abs_le]
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]

namespace Motion
variable (m : Motion)

theorem clock (hn : 16 ≤ n) {x : Pl n} (ht : 0 < t) (ht' : t < n)
    (hz : cellR (x,t) ∈ m.frame n) : 0 < m.t.real t ∧ m.t.real t < n := by
  have h := (m.mem_frame.mp hz).2.2.2.2
  rw [(m.mem_frame.mp hz).1] at h
  have h' : Band n (m.t.real (pos (cellR (J:=n) (x,t))).2.2) := h
  have e := clock_near x ht ht'
  rw [← m.t.isometry,abs_le] at e
  have g : (16:ℝ) ≤ n := by exact_mod_cast hn
  unfold Band at h'
  constructor <;> linarith

theorem site_pos (x : Pl n) (t : ℝ) :
    (pos (cellR (J:=n) (x,t))).1 = (x.1:ℕ) ∧
    (pos (cellR (J:=n) (x,t))).2.1 = (x.2:ℕ) := by
  unfold cellR
  split_ifs <;> norm_num [pos] <;> decide

theorem place {c : RC n n} (h : c ∈ m.frame n) {x : Pl n}
    (a : (pos c).1 = (x.1:ℕ)) (b : (pos c).2.1 = (x.2:ℕ))
    (a' : (pos (m.rc c)).1 = ((m.pl x).1:ℕ))
    (b' : (pos (m.rc c)).2.1 = ((m.pl x).2:ℕ)) :
    lift (m.pl x) = m.site (lift x) := by
  have e := (m.mem_frame.mp h).1
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg (fun p => p.2.1) e
  simp only [vec,a,b,a',b'] at e₁ e₂
  apply Prod.ext
  · change (((m.pl x).1:ℕ):ℤ) = m.x.idx 0 (x.1:ℕ)
    have he := m.x.int_idx (x.1:ℕ)
    push_cast at he
    exact_mod_cast e₁.trans he
  · change (((m.pl x).2:ℕ):ℤ) = m.y.idx 0 (x.2:ℕ)
    have he := m.y.int_idx (x.2:ℕ)
    push_cast at he
    exact_mod_cast e₂.trans he

theorem place_point {x : Pl n} (h : cellR (x,t) ∈ m.frame n) :
    lift (m.pl x) = m.site (lift x) :=
  m.place h (site_pos x t).1 (site_pos x t).2
    (by rw [m.rc_cellR]; exact (site_pos _ _).1) (by rw [m.rc_cellR]; exact (site_pos _ _).2)

theorem place_base (z : Pl n × Fin n) (h : (z,none) ∈ m.frame n) :
    lift (m.pl z.1) = m.site (lift z.1) ∧
      (((m.t.slot 1 z.2):ℕ):ℤ) = m.t.idx 1 (z.2:ℕ) := by
  refine ⟨m.place h (by simp [pos]) (by simp [pos]) (by simp [pos,base]) (by simp [pos,base]),?_⟩
  have e := congrArg (fun p => p.2.2) (m.mem_frame.mp h).1
  simp only [rc_none,base,pos,vec,reduceCtorEq,if_false,add_zero] at e
  have he : (((m.t.slot 1 z.2):ℕ):ℝ) = (m.t.idx 1 (z.2:ℕ) : ℝ) := by
    rw [show (m.t.idx 1 (z.2:ℕ) : ℝ) = m.t.real ((z.2:ℕ) + 1/2) - 1/2 by
      cases m.t <;> simp [Sign.idx,Sign.real] <;> ring]
    linarith
  exact_mod_cast he

end Motion
end FH.P84S
#print axioms FH.P84S.Motion.clock
#print axioms FH.P84S.Motion.place_point
#print axioms FH.P84S.Motion.place_base
