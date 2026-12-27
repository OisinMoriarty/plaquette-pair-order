/-
A paired trial cube at a central anchor, including both time endpoints.
The same relation may be used in either direction.
-/
import FH.P84S_Inside
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S.Motion

variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}

structure CR (m : Motion) (n : ℕ) [NeZero n] (Q Q' : Box) : Prop where
  box : Q' = m.box Q
  legal : FH.SY.allowed n n Q
  legal' : FH.SY.allowed n n Q'
  interior : Interior n Q
  interior' : Interior n Q'
  side : 3000 ≤ Q.s
  sub : cls' Q ⊆ m.frame n

namespace CR
variable (h : m.CR n Q Q')
include h

theorem cc : cls' (d:=n) (J:=n) Q' = (cls' Q).image m.rc := by rw [h.box,m.cells]

theorem symm : m.CR n Q' Q := by
  refine ⟨by rw [h.box,m.box_box],h.legal',h.legal,h.interior',h.interior,?_,?_⟩
  · rw [h.box]; exact h.side
  · rw [h.cc]
    exact (Finset.image_subset_image h.sub).trans (by rw [m.frame_image])

theorem large : 16 ≤ n := by
  exact_mod_cast (show (16:ℝ) ≤ n by linarith [h.legal.2.2.1,h.side])

theorem slots (t : ℝ) :
    m.t.real t ∈ Set.Ioo Q'.t0 Q'.t1 ↔ t ∈ Set.Ioo Q.t0 Q.t1 := by
  rw [h.box,m.times]

theorem cuts (t : ℝ) :
    m.t.real t ∈ Set.Icc Q'.t0 Q'.t1 ↔ t ∈ Set.Icc Q.t0 Q.t1 := by
  rw [h.box]
  simp only [Box.t1,Set.mem_Icc,Motion.box]
  cases m.t with
  | keep => rfl
  | turn k =>
    simp only [Sign.real,Sign.lower]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem base (x : Pl n) : inS Q' (m.pl x) ↔ inS Q x := by rw [h.box,m.base_mem]

theorem act (a : ℝ × Ac n) : inA Q' n (m.actP a) ↔ inA Q n a := by rw [h.box,m.inside]

theorem patch {ω ν : Hs n} {S : Finset (RC n n)} (hs : cls' Q ⊆ S)
    (k : m.Match S ω ν) {x : Pl n} (hx : inS Q x) {t : ℝ} (ht : t ∈ Set.Icc Q.t0 Q.t1) :
    m.Patch x t ω ν := by
  obtain ⟨a,b⟩ := h.interior.local_time ht
  obtain ⟨u,v⟩ := h.interior'.local_time ((h.cuts t).mpr ht)
  exact k x t a b u v (hs (h.interior.closed hx ht))
end CR

theorem tb (m : Motion) {a : Triple} {R : ℝ} (h : Tb a R Q) (g : (m.box Q).OnLattice) :
    Tb (m.vec a) R (m.box Q) := by
  refine ⟨h.s1,h.len,h.L,g,?_,?_,?_⟩
  · change |(mid (m.box Q)).1 - (m.vec a).1| ≤ Q.s/8+257
    rw [mid_box]
    simp only [vec,Sign.isometry]
    exact h.x1
  · change |(mid (m.box Q)).2.1 - (m.vec a).2.1| ≤ Q.s/8+257
    rw [mid_box]
    simp only [vec,Sign.isometry]
    exact h.x2
  · change |(mid (m.box Q)).2.2 - (m.vec a).2.2| ≤ Q.s/8
    rw [mid_box]
    simp only [vec,Sign.isometry]
    exact h.t

theorem sampled {a a' : Triple} {R : ℝ} (ha : m.AR n a a')
    (h3 : 3000 ≤ R) (hn : 200 * R ≤ n) (hB : Bl a (2*R) ⊆ m.frame n)
    {q q' : CbB n n} (eq : q'.1 = m.box q.1) (t : Tb a R q.1) :
    m.CR n q.1 q'.1 ∧ cls' q.1 ⊆ Bl (d:=n) (J:=n) a (2*R) ∧
    ∀ z ∈ Bl (d:=n) (J:=n) a (R/20), 0 < dep q.1 z := by
  have gt := trialC (d:=n) (J:=n) t h3
  have te : Tb a' R q'.1 := by
    rw [ha.1,eq]
    exact m.tb t (by rw [← eq]; exact q'.2.1.1)
  exact ⟨⟨eq,q.2,q'.2,trial_interior t ha.2.1 h3 hn,trial_interior te ha.2.2 h3 hn,
      h3.trans t.s1.1,gt.1.trans hB⟩,gt.1,
    fun z hz => lt_of_lt_of_le (by linarith [t.s1.1] : 0 < q.1.s/6) (gt.2 z hz).2⟩

end FH.P84S.Motion
#print axioms FH.P84S.Motion.CR.symm
#print axioms FH.P84S.Motion.CR.patch
#print axioms FH.P84S.Motion.sampled
