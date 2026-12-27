/-
  Operation B. Inherited crossings stay off the mesh time seams. Their
  totals are the boundary table of the actual grid and have zero sum
  with both the integer and parity conventions.
-/
import FH.SH_BGrid
import FH.SH_BFlux
import FH.QF_Int
noncomputable section
namespace FH.QG.SH.B
open FH FH.QF FH.KG FH.Fin Finset
variable {k m : ℕ} {Q : Box} {P : Params} {Pal : Palette} {lam : Record}
    {a ω : ℝ} {v : V3_D}

/-- Data of an aligned pure cube, collected from the hypotheses of Operation B. -/
structure Outer (P : Params) (Q : Box) (k m : ℕ) : Prop where
  lat : Q.OnLattice
  cv : X.CutConv Q
  x : Q.L1 = 2 ^ k * m
  y : Q.L2 = 2 ^ k * m
  t : Q.len = 2 ^ k * m
  s : Q.s = 2 ^ k * m
  B : (8192 : ℝ) ≤ P.B
  bm : P.B ≤ m
  dv : b₀ ∣ m

namespace Outer
theorem size (h : Outer P Q k m) : (P.B : ℝ) ≤ Q.s := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (P.B : ℝ) ≤ m := by exact_mod_cast h.bm
  rw [h.s]
  exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

theorem B0 (h : Outer P Q k m) : 0 < P.B := by
  have : (0 : ℝ) < P.B := by linarith [h.B]
  exact_mod_cast this
theorem m16 (h : Outer P Q k m) : (16 : ℝ) ≤ m := by
  have : (P.B : ℝ) ≤ m := by exact_mod_cast h.bm
  linarith [h.B]
theorem last (h : Outer P Q k m) : lastLevel P.B Q.s = k + lastLevel P.B m := by
  rw [h.s, last_e h.B0 h.bm]
theorem rB (h : Outer P Q k m) : (P.B : ℝ) ≤ Q.s / 2 ^ lastLevel P.B Q.s := by
  have hb : (0 : ℝ) < P.B := by exact_mod_cast h.B0
  have t := two_pow_lastLevel_le h.B0 h.size
  rw [le_div_iff₀ hb] at t
  rw [le_div_iff₀ (by positivity), mul_comm]; exact t
theorem nq (h : Outer P Q k m) : NQ Q 0 (lastLevel P.B Q.s) (Q.s / 2 ^ lastLevel P.B Q.s) := by
  refine ⟨h.lat, ?_, ?_, ?_, by positivity, rfl, h.B.trans h.rB⟩ <;> simp [h.x, h.y, h.t, h.s]
theorem ok (h : Outer P Q k m) : (coarse Q (2 ^ k) m).Ok Q m :=
  coarse_ok (by positivity) h.m16 h.x h.y (by push_cast; exact h.t)
theorem fit (h : Outer P Q k m) (hf : Pal.Fits P.B) :
    ∀ i < (coarse Q (2 ^ k) m).N, (coarse Q (2 ^ k) m).T i + Pal.lo Pal.N ≤ (coarse Q (2 ^ k) m).T (i + 1) := by
  intro i _
  have : (P.B : ℝ) ≤ m := by exact_mod_cast h.bm
  unfold Palette.Fits at hf
  simp [coarse]; linarith [h.B]

theorem gap (h : Outer P Q k m) (hf : Pal.Fits P.B) (hr : StdPorts Pal P Q lam)
    {b : Action} (hb : b ∈ lam.acts) (i : ℕ) :
    Pal.gap ≤ |b.t - tplane Q (lastLevel P.B Q.s) i| := by
  let J := lastLevel P.B Q.s
  obtain ⟨f0, f1, f2⟩ := foot_in hr.wf hr.half hb
  obtain ⟨⟨g1, g2⟩, -⟩ := dir h.nq b.f
  obtain ⟨e1, e2, e3⟩ := ends Q b.f J
  rw [← e1.1, ← e1.2] at f1; rw [← e2, ← e3] at f2
  obtain ⟨k1, h1, h2⟩ := g1.find f1.1 f1.2
  obtain ⟨k2, h3, h4⟩ := g2.find f2.1 f2.2
  have T := (hr.lat ⟨b.f, J, k1, k2⟩ (mem_tilesAt_D.2 ⟨rfl, h1, h3⟩) f0).2 b
    (List.mem_filter.2 ⟨hb, by simp only [decide_eq_true_eq, region_eq]; exact ⟨trivial, ⟨h2, h4⟩⟩⟩)
  obtain ⟨p, hp, t1, t2⟩ := T
  simp only at t1 t2
  rcases le_or_gt i k2 with hi | hi
  · exact le_trans (by linarith only [tplane_le Q J hi, lo_ge Pal p, t1]) (le_abs_self _)
  · have hw : Pal.lo Pal.N ≤ Q.len / 2 ^ J := by
      rw [show Q.len = Q.s from h.t.trans h.s.symm]
      exact le_trans (le_trans hf (div_le_self (by positivity) (by norm_num))) h.rB
    exact le_trans (by linarith only [tplane_lt Q J hi, lo_mono Pal hp, t2, hw]) (neg_le_abs _)

theorem ro (h : Outer P Q k m) (hf : Pal.Fits P.B) (hr : StdPorts Pal P Q lam) :
    Ro Q lam (Sm3 (coarse Q (2 ^ k) m)) := by
  refine ⟨hr.wf, hr.half, ?_⟩
  rintro b hb ⟨i, -, hi⟩
  have e : tplane Q (lastLevel P.B Q.s) (i * 2 ^ lastLevel P.B m) =
      (coarse Q (2 ^ k) m).T (i * (coarse Q (2 ^ k) m).R) := by
    rw [h.last, tplane, h.t, pow_add]
    simp only [coarse, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hgap := h.gap hf hr hb (i * 2 ^ lastLevel P.B m)
  change (coarse Q (2 ^ k) m).T (i * (coarse Q (2 ^ k) m).R) = b.t at hi
  rw [e, hi, sub_self, abs_zero] at hgap
  exact Pal.hgap.not_ge hgap

theorem sum_Z (h : Outer P Q k m) (hf : Pal.Fits P.B) (hr : StdPorts Pal P Q lam) :
    ∑ u ∈ cel (2 ^ k), obd (2 ^ k) (Bd Letter.n (coarse Q (2 ^ k) m) lam) u = 0 :=
  tot0 Letter.n rfl h.ok (h.ro hf hr) Pal (h.fit hf) hr.net
theorem sum_par (h : Outer P Q k m) (hf : Pal.Fits P.B) (hr : StdPorts Pal P Q lam) :
    ∑ u ∈ cel (2 ^ k), obd (2 ^ k) (Bd Letter.par (coarse Q (2 ^ k) m) lam) u = 0 :=
  tot0 Letter.par rfl h.ok (h.ro hf hr) Pal (h.fit hf) hr.par

/-- Error of an inherited port on one full m-face, from (R1). -/
theorem outer_error (h : Outer P Q k m) (hr : PortsB Pal P a ω k v Q lam)
    {T : Tile} (ht : T ∈ tilesAt k) :
    |flux P Q lam T - a * T.f.dot v * (m : ℝ) ^ 2| ≤ 4 + ω * a * (m : ℝ) ^ 2 := by
  obtain ⟨u, h1, h2⟩ := hr.anc
  have hj := (mem_tilesAt_D.1 ht).1
  have hall : T ∈ allTiles P.B Q :=
    mem_biUnion.2 ⟨k, mem_range.2 (by rw [h.last]; omega), ht⟩
  have hb := h2 T ht T hall rfl hj.ge (Set.Subset.refl _)
  have wt : T.width Q = m := by
    rw [Tile.width, hj, h.s]; field_simp
  rw [wt] at hb
  refine (abs_sub_le _ (u T * (m : ℝ)^2) _).trans (add_le_add hb ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
  exact mul_le_mul_of_nonneg_right (h1 T ht) (sq_nonneg _)

end Outer
#print axioms Outer.ro
#print axioms Outer.sum_Z
#print axioms Outer.sum_par
#print axioms Outer.outer_error
end FH.QG.SH.B
