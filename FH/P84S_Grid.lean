/-
Affine rounding with a phase carried modulo the coarse lattice.
The two endpoints of each half-open spatial interval exchange on
integer sites. The half-open time intervals use the admission margin.
-/
import FH.P84S_Boxes
import FH.P84S_Planes
import FH.R7_Ord
open scoped ENNReal
noncomputable section
namespace FH.P84S

lemma round_shift {o z o' : ℤ} (h : (256:ℤ) ∣ o + z - o') (up : Bool) (m : ℚ) :
    roundTo o' up (m + z) = roundTo o up m + z := by
  obtain ⟨d,hd⟩ := h
  rw [show o' = o + z - 256*d by omega]
  have e : (m + z - ((o + z - 256*d : ℤ) : ℚ)) / b₀ =
      (m - o) / b₀ + d := by norm_num [b₀]; ring
  unfold roundTo
  rw [e,Int.ceil_add_intCast,Int.floor_add_intCast]
  split <;> norm_num [b₀] <;> ring

lemma xplane_shift {o z o' : ℤ} (h : (256:ℤ) ∣ o + z - o') (up : Bool)
    (l r : ℤ) (j k : ℕ) :
    xplane o' up (l+z) (r+z) j k = xplane o up l r j k + z := by
  induction j generalizing k with
  | zero => simp only [xplane]; split <;> rfl
  | succ j ih =>
    simp only [xplane]
    split
    · exact ih _
    · rw [ih,ih,← round_shift h]
      congr 1; push_cast; ring

namespace Sign
variable (σ : Sign) {j k : ℕ}

def cut (j k : ℕ) : ℕ := if σ.rev then 2^j - k else k
def lane (j k : ℕ) : ℕ := if σ.rev then 2^j - (k+1) else k

lemma cut_bound (h : k ≤ 2^j) : σ.cut j k ≤ 2^j := by
  unfold cut; split <;> omega
lemma lane_bound (h : k < 2^j) : σ.lane j k < 2^j := by
  unfold lane; split <;> omega
lemma cut_cut (h : k ≤ 2^j) : σ.cut j (σ.cut j k) = k := by
  cases e : σ.rev <;> simp [cut,e]; omega
lemma lane_lane (h : k < 2^j) : σ.lane j (σ.lane j k) = k := by
  cases e : σ.rev <;> simp [lane,e]; omega

theorem spatial_plane (o : ℤ) (up : Bool) (x : ℤ) (L : ℕ) (h : k ≤ 2^j) :
    xplane (σ.axisPhase o) (σ.flip up) (σ.start x L) (σ.start x L + L) j (σ.cut j k) =
    σ.idx (-1) (xplane o up x (x+L) j k) := by
  cases σ with
  | keep => rfl
  | turn c =>
    have hz : (256:ℤ) ∣ 1 - o + c - (Sign.turn c).axisPhase o := by
      have := (Sign.turn c).phase_offset o
      simp only [idx] at this; omega
    rw [show (Sign.turn c).start x L + L = 1-x+c by simp [start]; ring,
      show (Sign.turn c).start x L = 1-(x+L)+c by simp [start]; ring,
      xplane_shift hz]
    change xplane _ (!up) _ _ _ (2^j-k) + c = _
    rw [R7.xplane_neg _ _ _ _ _ _ h, idx]; ring

theorem spatial_member (o : ℤ) (up : Bool) (x : ℤ) (L : ℕ) (h : k < 2^j) (u : ℤ) :
    (σ.idx 0 u : ℝ) ∈ Set.Ico
      (xplane (σ.axisPhase o) (σ.flip up) (σ.start x L) (σ.start x L + L) j (σ.lane j k) : ℝ)
      (xplane (σ.axisPhase o) (σ.flip up) (σ.start x L) (σ.start x L + L) j (σ.lane j k + 1) : ℝ) ↔
    (u : ℝ) ∈ Set.Ico (xplane o up x (x+L) j k : ℝ) (xplane o up x (x+L) j (k+1) : ℝ) := by
  cases σ with
  | keep => rfl
  | turn c =>
    rw [show (Sign.turn c).lane j k + 1 = (Sign.turn c).cut j k by
      simp only [lane,cut,rev,if_true]; omega,
      show (Sign.turn c).lane j k = (Sign.turn c).cut j (k+1) by rfl,
      spatial_plane _ _ _ _ _ h, spatial_plane _ _ _ _ _ h.le]
    simp only [Set.mem_Ico,Int.cast_le,Int.cast_lt,idx,Nat.succ_eq_add_one]; omega
end Sign

namespace Motion
variable (m : Motion) (Q : Box) {j k : ℕ}

theorem spatial1 (h : k < 2^j) (x : Site) :
    ((m.site x).1 : ℝ) ∈ ivl1 (m.box Q) j (m.x.lane j k) ↔
    (x.1 : ℝ) ∈ ivl1 Q j k := m.x.spatial_member _ _ _ _ h _

theorem spatial2 (h : k < 2^j) (x : Site) :
    ((m.site x).2 : ℝ) ∈ ivl2 (m.box Q) j (m.y.lane j k) ↔
    (x.2 : ℝ) ∈ ivl2 Q j k := m.y.spatial_member _ _ _ _ h _

theorem time_plane (h : k ≤ 2^j) :
    tplane (m.box Q) j (m.t.cut j k) = m.t.real (tplane Q j k) := by
  cases ht : m.t with
  | keep => simp [tplane,box,ht,Sign.lower,Sign.cut,Sign.rev,Sign.real]
  | turn c =>
    exact plane_reflect (s:=c) (by simp [box,ht,Sign.lower]) rfl h

theorem time_member {P : Params} {H : ℝ≥0∞} {lam : Record} {a : Action}
    (ha : Admitted P H Q lam) (hi : a ∈ lam.acts)
    (hj : j ≤ lastLevel P.B Q.s) (hk : k < 2^j) :
    m.t.real a.t ∈ ivlt (m.box Q) j (m.t.lane j k) ↔ a.t ∈ ivlt Q j k := by
  cases ht : m.t with
  | keep => simp [ivlt,tplane,box,ht,Sign.lower,Sign.lane,Sign.rev,Sign.real]
  | turn c => exact admitted_ivlt ha hi (s:=c) (by simp [box,ht,Sign.lower]) rfl hj hk
end Motion
end FH.P84S
#print axioms FH.P84S.round_shift
#print axioms FH.P84S.Sign.spatial_plane
#print axioms FH.P84S.Sign.spatial_member
#print axioms FH.P84S.Motion.time_plane
#print axioms FH.P84S.Motion.time_member
