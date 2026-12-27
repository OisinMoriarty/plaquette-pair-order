/-
Signed torus coordinates and affine maps of centres. At the antipodal
tie only the absolute cdf is invariant. The signed representative is
used only after proving it belongs to an interval shorter than a half
period.
-/
import FH.P84S_Motion
import FH.CN_Flag
open FH.PA FH.PB
noncomputable section
namespace FH.P84S
variable {n : ℕ} [NeZero n] {σ : Sign} {x y : ℝ}

def Maps (n : ℕ) (σ : Sign) (x y : ℝ) : Prop :=
  ∃ k : ℤ, y = σ.real x - (n:ℝ) * k

theorem Sign.slot_maps (σ : Sign) (k : ℤ) (i : Fin n) :
    Maps n σ ((i:ℕ) + (k:ℝ)/2) ((σ.slot k i:ℕ) + (k:ℝ)/2) := by
  let z := σ.idx k (i:ℕ)
  have hn : 0 < (n:ℤ) := Int.natCast_pos.mpr (NeZero.pos _)
  have e : ((σ.slot k i:ℕ) : ℤ) = z - (n:ℤ) * (z / n) := by
    change ((z % (n:ℤ)).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'),Int.emod_def]
  have e' := congrArg (fun k : ℤ => (k:ℝ)) e
  push_cast at e'
  refine ⟨z / n,?_⟩
  rw [e']
  have w : (z:ℝ) + (k:ℝ)/2 = σ.real ((i:ℕ) + (k:ℝ)/2) := by
    unfold z
    cases σ <;> simp [Sign.idx,Sign.real] <;> ring
  linarith

omit [NeZero n] in
theorem Maps.exact (h : Maps n σ x y) (hx : 0 < σ.real x ∧ σ.real x < n)
    (hy : 0 ≤ y ∧ y ≤ n) : y = σ.real x := by
  obtain ⟨k,hk⟩ := h
  have hn : 0 < (n:ℝ) := hx.1.trans hx.2
  rcases lt_trichotomy k 0 with h|h|h
  · have he : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left he hn.le]
  · simpa only [h,Int.cast_zero,mul_zero,sub_zero] using hk
  · have he : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left he hn.le]

theorem Maps.abs (h : Maps n σ x y) (a : ℝ) :
    |cdf n (y - σ.real a)| = |cdf n (x - a)| := by
  obtain ⟨k,rfl⟩ := h
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have sh (t : ℝ) : cdf n (t - n * k) = cdf n t := by
    unfold cdf
    rw [show (t - n * k) / n = t / n - (k:ℝ) by field_simp,round_sub_intCast]
    push_cast; ring
  rw [show σ.real x - n * k - σ.real a = σ.real x - σ.real a - n * k by ring,sh]
  cases σ with
  | keep => rfl
  | turn l =>
    simp only [Sign.real]
    rw [show (l:ℝ) - x - (l - a) = -(x - a) by ring,cdf_symm hn]

abbrev Triple := ℝ × ℝ × ℝ

namespace Motion
variable (m : Motion) (c : RC n n)

def vec (a : Triple) : Triple := (m.x.real a.1,m.y.real a.2.1,m.t.real a.2.2)

@[simp] theorem vec_vec (a : Triple) : m.vec (m.vec a) = a := by simp [vec]

omit [NeZero n] in
lemma pos_off :
    pos c = (((c.1.1.1:ℕ):ℝ) + (off c.2 0:ℝ)/2,
      ((c.1.1.2:ℕ):ℝ) + (off c.2 1:ℝ)/2,
      ((c.1.2:ℕ):ℝ) + ((1 + off c.2 2:ℤ):ℝ)/2) := by
  simp only [pos,off,Prod.mk.injEq]
  split_ifs <;> norm_num <;> ring

theorem pos_maps : Maps n m.x (pos c).1 (pos (m.rc c)).1 ∧
    Maps n m.y (pos c).2.1 (pos (m.rc c)).2.1 ∧
    Maps n m.t (pos c).2.2 (pos (m.rc c)).2.2 := by
  rw [pos_off,pos_off]
  exact ⟨m.x.slot_maps _ _,m.y.slot_maps _ _,m.t.slot_maps _ _⟩

theorem pl_maps (p : Pl n) :
    Maps n m.x ((p.1:ℕ):ℝ) (((m.pl p).1:ℕ):ℝ) ∧
    Maps n m.y ((p.2:ℕ):ℝ) (((m.pl p).2:ℕ):ℝ) := by
  simpa only [pl,Int.cast_zero,zero_div,add_zero] using
    And.intro (m.x.slot_maps 0 p.1) (m.y.slot_maps 0 p.2)

theorem distance (a : Triple) :
    dP n n (pos (m.rc c)) (m.vec a) = dP n n (pos c) a := by
  obtain ⟨h₁,h₂,h₃⟩ := m.pos_maps c
  simp only [dP,vec,h₁.abs,h₂.abs,h₃.abs]

theorem ball (a : Triple) (ρ : ℝ) :
    Bl (d:=n) (J:=n) (m.vec a) ρ = (Bl a ρ).image m.rc := by
  ext c
  constructor
  · intro hc
    refine Finset.mem_image.mpr ⟨m.rc c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,m.rc_rc _⟩
    rw [← m.distance]
    rw [m.rc_rc]
    exact (Finset.mem_filter.mp hc).2
  · intro hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [m.distance]
    exact (Finset.mem_filter.mp hu).2

theorem ball_back {W : Finset (RC n n)} {a : Triple} {ρ : ℝ}
    (h : Bl (m.vec a) ρ ⊆ W.image m.rc) : Bl a ρ ⊆ W := by
  rw [m.ball] at h
  intro c hc
  obtain ⟨c',hc',e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem m.rc hc))
  exact m.inj_rc e ▸ hc'

end Motion
end FH.P84S
#print axioms FH.P84S.Sign.slot_maps
#print axioms FH.P84S.Maps.exact
#print axioms FH.P84S.Maps.abs
#print axioms FH.P84S.Motion.distance
#print axioms FH.P84S.Motion.ball
