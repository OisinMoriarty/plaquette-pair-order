/-
FH.SH_D17a: small parts for Theorem D.17: the boundary means of the cube field are the flux system (`me_l`), the field extended by zero (`gx`), the volume of a near-cube, the class of records is monotone in the separation exponent. No axioms, no `sorry`.
-/
import FH.SH_G7
import FH.X_Grid17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- the cube of the finest level at a tile of it -/
def tp (m : ℕ) (κ : K3) (f : Face) (k : ℕ × ℕ) : K3 := match f with
  | .x1lo => (2 ^ m * κ.1, 2 ^ m * κ.2.1 + k.1, 2 ^ m * κ.2.2 + k.2) | .x1hi => (2 ^ m * κ.1 + (2 ^ m - 1), 2 ^ m * κ.2.1 + k.1, 2 ^ m * κ.2.2 + k.2)
  | .x2lo => (2 ^ m * κ.1 + k.1, 2 ^ m * κ.2.1, 2 ^ m * κ.2.2 + k.2) | .x2hi => (2 ^ m * κ.1 + k.1, 2 ^ m * κ.2.1 + (2 ^ m - 1), 2 ^ m * κ.2.2 + k.2)
  | .tlo => (2 ^ m * κ.1 + k.1, 2 ^ m * κ.2.1 + k.2, 2 ^ m * κ.2.2) | .thi => (2 ^ m * κ.1 + k.1, 2 ^ m * κ.2.1 + k.2, 2 ^ m * κ.2.2 + (2 ^ m - 1))
theorem me_top (g : K3 → Face → ℝ) : ∀ m κ f k, k.1 < 2 ^ m → k.2 < 2 ^ m → me g m κ f m k = g (tp m κ f k) f
  | 0, κ, f, k, h1, h2 => by
    obtain ⟨k1, k2⟩ := k; simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2
    cases f <;> simp [me, tp]
  | m + 1, κ, f, k, h1, h2 => by
    simp only [me]
    rw [me_top g m _ f _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))]
    congr 1
    have a1 := Nat.div_add_mod k.1 (2 ^ m); have a2 := Nat.div_add_mod k.2 (2 ^ m)
    have p : 0 < 2 ^ m := by positivity
    have e1 : ∀ x y q : ℕ, 2 ^ m * y + q = x → ∀ z : ℕ, 2 ^ m * (2 * z + y) + q = 2 ^ (m + 1) * z + x := fun x y q h z => by rw [← h, pow_succ]; ring
    have e2 : ∀ z : ℕ, 2 ^ m * (2 * z) = 2 ^ (m + 1) * z := fun z => by rw [pow_succ]; ring
    have e3 : ∀ z : ℕ, 2 ^ m * (2 * z + 1) + (2 ^ m - 1) = 2 ^ (m + 1) * z + (2 ^ (m + 1) - 1) := fun z => by
      have : 2 ^ m * (2 * z + 1) = 2 ^ (m + 1) * z + 2 ^ m := by rw [pow_succ]; ring
      rw [this, pow_succ]; omega
    cases f <;> simp only [tp, cc, e1 _ _ _ a1, e1 _ _ _ a2, e2, e3]
theorem tp0 (e : ℕ) (f : Face) (k : ℕ × ℕ) : tp e (0, 0, 0) f k = cubeAt f e k.1 k.2 := by cases f <;> simp [tp, cubeAt]
theorem me_l {l : FluxSys_D} (hl : Additive l) {g : K3 → Face → ℝ} {e : ℕ} (hb : ∀ T ∈ tilesAt e, g (cubeAt T.f e T.k1 T.k2) T.f = 4 ^ e * l T) :
    ∀ i j, i + j = e → ∀ f (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → me g e (0, 0, 0) f j k = 4 ^ j * l ⟨f, j, k.1, k.2⟩
  | 0, j, h, f, k, h1, h2 => by
    obtain rfl : j = e := by omega
    rw [me_top g j _ f k h1 h2, tp0]; exact hb ⟨f, j, k.1, k.2⟩ (mem_tilesAt_D.2 ⟨rfl, h1, h2⟩)
  | i + 1, j, h, f, k, h1, h2 => by
    rw [me_add, hl ⟨f, j, k.1, k.2⟩ ⟨h1, h2⟩]
    have : ∀ c, me g e (0, 0, 0) f (j + 1) (kid k c) = 4 ^ (j + 1) * l ⟨f, j + 1, (kid k c).1, (kid k c).2⟩ := fun c => by
      have := c.2
      exact me_l hl hb i (j + 1) (by omega) f (kid k c) (by simp only [kid]; rw [pow_succ]; omega) (by simp only [kid]; rw [pow_succ]; omega)
    rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.mul_sum]
    simp only [Fin.sum_univ_four, Finset.sum_range_succ, Finset.sum_range_zero, kid]
    norm_num
    rw [pow_succ]; ring
open Classical in
/-- the field, zero outside the root -/
def gx (e : ℕ) (g : K3 → Face → ℝ) (k : K3) (f : Face) : ℝ := if k ∈ cubes e then g k f else 0
theorem mem_cubes {e : ℕ} {k : K3} : k ∈ cubes e ↔ In e k := by simp [cubes, In]
theorem gx_nb {l : FluxSys_D} {e : ℕ} {g : K3 → Face → ℝ} {b : K3 → ℝ} (h : CubeField l e g b) : NbF (gx e g) e := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have m : ((k.1 + 1, k.2.1, k.2.2) : K3) ∈ cubes e ↔ k ∈ cubes e := by simp only [mem_cubes, In]; omega
    unfold gx
    by_cases h1 : k ∈ cubes e
    · rw [if_pos h1, if_pos (m.2 h1)]; exact h.n1 k h1 hk
    · rw [if_neg h1, if_neg fun h2 => h1 (m.1 h2), neg_zero]
  · have m : ((k.1, k.2.1 + 1, k.2.2) : K3) ∈ cubes e ↔ k ∈ cubes e := by simp only [mem_cubes, In]; omega
    unfold gx
    by_cases h1 : k ∈ cubes e
    · rw [if_pos h1, if_pos (m.2 h1)]; exact h.n2 k h1 hk
    · rw [if_neg h1, if_neg fun h2 => h1 (m.1 h2), neg_zero]
  · have m : ((k.1, k.2.1, k.2.2 + 1) : K3) ∈ cubes e ↔ k ∈ cubes e := by simp only [mem_cubes, In]; omega
    unfold gx
    by_cases h1 : k ∈ cubes e
    · rw [if_pos h1, if_pos (m.2 h1)]; exact h.n3 k h1 hk
    · rw [if_neg h1, if_neg fun h2 => h1 (m.1 h2), neg_zero]
theorem gx_bd (e : ℕ) (g : K3 → Face → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k f, |gx e g k f| ≤ B := by
  refine ⟨∑ k ∈ cubes e, ∑ f, |g k f|, by positivity, fun k f => ?_⟩
  unfold gx; split_ifs with h
  · exact (Finset.single_le_sum (f := fun f => |g k f|) (fun f _ => abs_nonneg _) (Finset.mem_univ f)).trans (Finset.single_le_sum (f := fun k => ∑ f, |g k f|) (fun k _ => by positivity) h)
  · rw [abs_zero]; positivity
theorem cubeAt_mem {e : ℕ} {f : Face} {a b : ℕ} (h1 : a < 2 ^ e) (h2 : b < 2 ^ e) : cubeAt f e a b ∈ cubes e := by
  have : 0 < 2 ^ e := by positivity
  rw [mem_cubes]; cases f <;> simp only [cubeAt, In] <;> refine ⟨?_, ?_, ?_⟩ <;> omega
/-- the volume of a near-cube -/
theorem vol_nc {W : Box} {k η : ℝ} (hW : W.IsNearCube k) (k0 : 0 ≤ k) (hs : 0 < W.s) (h1 : k ≤ W.s) (hη : 7 * k ≤ η * W.s) : W.vol ≤ (1 + η) * W.s ^ 3 := by
  obtain ⟨-, a1, a2, a3⟩ := hW
  have a1 := (abs_le.1 a1).2; have a2 := (abs_le.1 a2).2; have a3 := (abs_le.1 a3).2
  have b1 : (0 : ℝ) ≤ W.L1 := Nat.cast_nonneg _; have b2 : (0 : ℝ) ≤ W.L2 := Nat.cast_nonneg _; have b3 := W.hlen.le
  unfold Box.vol
  calc (W.L1 : ℝ) * W.L2 * W.len ≤ (W.s + k) * (W.s + k) * (W.s + k) := by gcongr <;> linarith
    _ ≤ W.s ^ 3 + 7 * k * W.s ^ 2 := by
        have h2 : k ^ 2 ≤ k * W.s := by nlinarith
        have h3 : k ^ 3 ≤ k * W.s ^ 2 := by
          calc k ^ 3 = k * k ^ 2 := by ring
            _ ≤ k * W.s ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
    _ ≤ W.s ^ 3 + η * W.s * W.s ^ 2 := by gcongr
    _ = _ := by ring
theorem ClassA.mono {P : Params} {A₅ C C' : ℝ} {Q : Box} {lam : Record} (h : ClassA P A₅ C Q lam) (hC : C ≤ C') (h1 : 1 ≤ Q.s) : ClassA P A₅ C' Q lam := by
  have k : Q.s ^ (-C') ≤ Q.s ^ (-C) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  obtain ⟨a, b, d⟩ := h
  exact ⟨a, b, ⟨d.pin, d.near, d.foot, d.sepSelf.imp fun h => k.trans h, fun a ha t ht => k.trans (d.sepClock a ha t ht), fun a ha i hi => k.trans (d.sepPlane a ha i hi), d.condQ⟩⟩
theorem Ys_le {Y : ℝ} : ∀ i, Ys Y i + 1 ≤ 100 ^ i * (Y + 1)
  | 0 => by simp [Ys]
  | i + 1 => by have := Ys_le (Y := Y) i; show 100 * Ys Y i + 8 + 1 ≤ _; rw [pow_succ]; linarith
variable {Pal : Palette} {P : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ a Y An M' : ℝ} {gg : K3 → Face → ℝ} {e : ℕ} {κ : K3} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
/-- a cell away from the wall is a regular box -/
theorem NdV.inner (n : NdV Pal P c Q₀ l₀ G δ a gg Y An M' e e κ W r I u em) (h1 : 0 < κ.1 ∧ κ.1 + 1 < 2 ^ e) (h2 : 0 < κ.2.1 ∧ κ.2.1 + 1 < 2 ^ e) (h3 : 0 < κ.2.2 ∧ κ.2.2 + 1 < 2 ^ e) :
    Regular Pal P W r (fun f => a * gg κ f + u f) ∧ ∀ f, |u f| ≤ An := by
  have hI : ∀ f, f ∉ I := fun f hf => by have := n.ibd f hf; cases f <;> simp only [Bdf] at this <;> omega
  refine ⟨⟨n.wf, fun a ha => n.half a ha (hI _), fun f => ?_, n.site.imp fun h1 h2 => h1 (hI _) (hI _) h2, n.net, n.par⟩, fun f => n.anch f (hI f)⟩
  have := n.reg f (hI f)
  simp only [Nat.sub_self] at this
  exact ⟨this.lat, this.tem, this.r1⟩
end FH.QG.SH
