/-
One spatial strip with offsets that work simultaneously for every permitted translation.
-/
import FH.AE_Width
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

structure Span where
  left : ℤ
  wide : ℕ

structure SpanSpec (o : ℤ) (up : Bool) (u : ℝ) (j k : ℕ) (S : Span) : Prop where
  start : 0 ≤ S.left
  stop : S.left+S.wide ≤ Lof u
  size : (u/2^j)/2 ≤ S.wide ∧ (S.wide:ℝ) ≤ 2*(u/2^j)
  endpoints : ∀ a, (b₀:ℤ) ∣ a-o →
    xplane o up a (a+Lof u) j k = a + S.left ∧
    xplane o up a (a+Lof u) j (k+1) = a + S.left + S.wide

theorem end_points (o : ℤ) (up : Bool) (a b : ℤ) (j : ℕ) :
    xplane o up a b j 0 = a ∧ xplane o up a b j (2^j) = b := by
  induction j with
  | zero => simp [xplane]
  | succ j ih =>
    rw [show (2:ℕ)^(j+1) = 2*2^j by ring,xplane_even]
    exact ⟨(by simpa using (xplane_even o up a b j 0).trans ih.1),ih.2⟩

theorem strip (o : ℤ) (up : Bool) (hr : 256 ≤ u/2^j) (hk : k < 2^j) :
    ∃ S, SpanSpec o up u j k S := by
  let p := xplane o up o (o+Lof u) j
  have b : (b₀:ℤ) ∣ o-o := by simp
  have l : b₀ ∣ Lof u := dvd_mul_right _ _
  have hp : ∀ i < 2^j, p i ≤ p (i+1) :=
    fun i hi => (W8.piece o o _ up b l j i hi).1
  have m : ∀ i ≤ 2^j, ∀ k ≤ i, p k ≤ p i := by
    intro i
    induction i with
    | zero => intro _ n hn; rw [Nat.eq_zero_of_le_zero hn]
    | succ i ih =>
      intro hi n hn
      rcases eq_or_lt_of_le hn with h|h
      · exact h ▸ le_rfl
      exact (ih (by omega) n (by omega)).trans (hp _ hi)
  have e : p 0 = o ∧ p (2^j) = o+Lof u := end_points _ _ _ _ _
  have lo := m k hk.le 0 (Nat.zero_le _)
  have hi := m _ le_rfl (k+1) hk
  have nd := hp _ hk
  let w := p (k+1)-p k
  have t : (w.toNat:ℤ) = w := Int.toNat_of_nonneg (sub_nonneg.mpr nd)
  obtain ⟨_,p1,p2⟩ := W8.piece o o _ up b l j k hk
  have l1 : (b₀:ℤ) ∣ w := by
    rw [show w = (p (k+1)-o)-(p k-o) by unfold w;ring]
    exact dvd_sub p2 p1
  refine ⟨⟨p k - o,w.toNat⟩,?_,?_,?_,?_⟩
  · dsimp; omega
  · change p k - o + (w.toNat:ℤ) ≤ Lof u
    rw [t]; unfold w;omega
  · have hu : 0 ≤ u := by
      have a := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).1 hr
      exact (by positivity : (0:ℝ) ≤ 256*2^j).trans a
    have c : |(w:ℝ)-(Lof u:ℝ)/2^j| < 256 := by
      simpa only [zero_div,add_zero] using FH.Fin.tile_width o up o (Lof u) b l (Lof u) 0 (by simp) j k hk
    have we : (w.toNat:ℝ) = (w:ℝ) := by exact_mod_cast t
    simpa only [we] using width_bounds l1 (refine_width l1 l (Lof_near hu) c) hr
  · intro a h
    have s : ∀ i, xplane o up a (a+Lof u) j i = p i + (a-o) := by
      intro i
      simpa only [show o+(a-o)=a by ring,show o+Lof u+(a-o) = a+Lof u by ring]
        using FH.QG.SH.B.xp_shift o up h o (o+Lof u) j i
    rw [s,s]
    change p k+(a-o) = a+(p k-o) ∧ p (k+1)+(a-o) = a+(p k-o)+(w.toNat:ℤ)
    rw [t];unfold w;constructor <;> ring
#print axioms strip
end FH.QG.SH.MF.Tr.R12
