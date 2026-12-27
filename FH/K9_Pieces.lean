/-
K9_Pieces. (H19) at one history: the integrand of `V84Z.third_law` for the cut
family, all bins and signs, cut into the pieces of `Clause3`.
  T3_eq    one bin: bare + (i) + (ii) + (iii) + (iv), W the row at the times u3
  Kl Klv Kvv   the kernels (i), (ii), (iv); W is replaced by its value `Wc` at
               the time moved into the closed cell of the bin
  Xb Zb    the two parts of (iii)
  split    the sum of all bins = bare + pieces + the errors of the replacement
-/
import FH.K9_Parts

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz KK two DenLoc cl cl_units)
open FH.Q84.Need (cutO cutV)
open FH.K8 (dc dc_mem)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]

/-- the unit cell of a bin -/
def kc (J : ℕ) [NeZero J] {m : ℕ} (k : Fin (m^2)) : Fin J := dc J (lft J (m^2) k)

theorem kc_val {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (k : Fin (m^2)) : ((kc J k : Fin J) : ℕ) = ucell J m k := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  obtain ⟨a, a'⟩ := bin_cell hJ hm hd (k:ℕ)
  have l := ucell_lt hJ hm hd k.isLt
  have p : (0:ℝ) < (J:ℝ)/((m^2:ℕ):ℝ) := by
    have : 0 < m^2 := by positivity
    have h1 : (0:ℝ) < J := by exact_mod_cast hJ
    have h2 : (0:ℝ) < ((m^2:ℕ):ℝ) := by exact_mod_cast this
    exact div_pos h1 h2
  have f : ⌊lft J (m^2) k⌋₊ = ucell J m k := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans a)).2 ⟨a, by linarith⟩
  change min ⌊lft J (m^2) k⌋₊ (J-1) = _
  rw [f]; omega

section defs
variable (b ε P hor J c R₀ N) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
  (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (l : Link d → E) (m : ℕ)

/-- row minus offset at the first (r = false) or second density time -/
def Ww (r : Bool) (s : Bool) (k : Fin (m^2)) (e : Link d) (γ : HB d J) : ℂ :=
  Vt b ε P hor J c R₀ N (f e) (FH.V84S.pt J m (if r then 2 else 1) s k) γ - o e
/-- the same in the closed cell of the bin -/
def Wc (r : Bool) (s : Bool) (k : Fin (m^2)) (e : Link d) (γ : HB d J) : ℂ :=
  Vt b ε P hor J c R₀ N (f e) (ctime (kc J k : Fin J) (rawk J m (if r then 2 else 1) s k)) γ - o e

def s0 (k : Fin (m^2)) (e : Link d) : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E)) := update vacant 0 (some (.inr (k,l e)))
def s1 (k : Fin (m^2)) (e : Link d) (x : HI.Site d) : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E)) := update (s0 l m k e) 1 (some (.inl (false,vP d x)))
def s3 (k : Fin (m^2)) (e : Link d) (x : HI.Site d) : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E)) := update (s0 l m k e) 3 (some (.inl (true,vP d x)))
def s4 (k : Fin (m^2)) (e : Link d) (x y : HI.Site d) : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E)) := update (s1 l m k e x) 3 (some (.inl (true,vP d y)))

/-- a coefficient at the times u3 -/
def co (s s' : Bool) (k : Fin (m^2)) (a : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (v : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E))) : ℂ :=
  cf b ε P hor c R₀ N ρ τ m (u3 J m s s' k) (u3_mem J m s s' k) a.1 γ v

/-- the ordinary events of the bin -/
def Sb (k : Fin (m^2)) (e : Link d) (γ : HB d J) : ℂ :=
  ∑ i, V84Z.sl (p3 (d := d) (f e) (l e) k 0) (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ i)
/-- the second density block -/
def Gb (s s' : Bool) (k : Fin (m^2)) (e : Link d) (γ : HB d J) : ℂ :=
  V84Z.blk (p3 (d := d) (f e) (l e) k) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k) (u3_mem J m s s' k))
    (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) {1,3}

/-- the integrand of `third_law` in one bin -/
def T3 (s s' : Bool) (k : Fin (m^2)) (e : Link d) (γ : HB d J) : ℂ :=
  let p := p3 (d := d) (f e) (l e) k
  let u := V84Z.blk p ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k) (u3_mem J m s s' k))
    (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅)
  let A := ∑ i, V84Z.sl (p 0) (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ i)
  let R := V84Z.rd (p 1) (V84Z.dens d J (Readout.sample (u3 J m s s' k) (u3_mem J m s s' k)) γ) + u {1} + -(o e:ℂ)
  let R' := V84Z.rd (p 3) (V84Z.dens d J (Readout.sample (u3 J m s s' k) (u3_mem J m s s' k)) γ) + u {3} + -(o e:ℂ)
  A * R * R' + u {0} * R * R' + (u {0,1} * R' + u {0,3} * R) + (A + u {0}) * u {1,3} + u {0,1,3}

/-- (i) -/
def Kl (a : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (z : Link d × Fin J) : ℂ :=
  avB fun s s' => ∑ k, if kc J k = z.2 then co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k z.1) *
    (Wc b ε P hor J c R₀ N f o m false s k z.1 γ * Wc b ε P hor J c R₀ N f o m true s' k z.1 γ) else 0
/-- (ii); the factor 2 of `J86S.lv` is taken out here -/
def Klv (a : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (z : Link d × Fin J) (x : J86.Cell d J) : ℂ :=
  2⁻¹ * (avB (fun s s' => ∑ k, if kc J k = z.2 ∧ dc J (u3 J m s s' k false) = x.2 then
      co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k z.1 x.1) * Wc b ε P hor J c R₀ N f o m true s' k z.1 γ else 0) +
    avB (fun s s' => ∑ k, if kc J k = z.2 ∧ dc J (u3 J m s s' k true) = x.2 then
      co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k z.1 x.1) * Wc b ε P hor J c R₀ N f o m false s k z.1 γ else 0))
/-- (iv) -/
def Kvv (a : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (z : Link d × Fin J) (x y : J86.Cell d J) : ℂ :=
  avB fun s s' => ∑ k, if kc J k = z.2 ∧ dc J (u3 J m s s' k false) = x.2 ∧ dc J (u3 J m s s' k true) = y.2 then
    co b ε P hor J c R₀ N ρ τ m s s' k a γ (s4 l m k z.1 x.1 y.1) else 0
/-- (iii), ordinary events -/
def Xb (q : Fin J) (e : Link d) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ k, if kc J k = q then Sb J ρ f l m k e γ * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ else 0
/-- (iii), corrections -/
def Zb (a : Lab' b ε P hor d J c R₀ N) (q : Fin J) (e : Link d) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ k, if kc J k = q then co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ else 0
/-- the bare part in one cell -/
def Ab (z : Link d × Fin J) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ k, if kc J k = z.2 then Sb J ρ f l m k z.1 γ * (Ww b ε P hor J c R₀ N f o m false s k z.1 γ * Ww b ε P hor J c R₀ N f o m true s' k z.1 γ) else 0
/-- error of the replacement in (i) -/
def Er1 (a : Lab' b ε P hor d J c R₀ N) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ e, ∑ k, co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) *
    (Ww b ε P hor J c R₀ N f o m false s k e γ * Ww b ε P hor J c R₀ N f o m true s' k e γ -
      Wc b ε P hor J c R₀ N f o m false s k e γ * Wc b ε P hor J c R₀ N f o m true s' k e γ)
/-- error of the replacement in (ii) -/
def Er2 (a : Lab' b ε P hor d J c R₀ N) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ e, ∑ k, ∑ x, (f e x : ℂ) *
    (co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k e x) * (Ww b ε P hor J c R₀ N f o m true s' k e γ - Wc b ε P hor J c R₀ N f o m true s' k e γ) +
     co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k e x) * (Ww b ε P hor J c R₀ N f o m false s k e γ - Wc b ε P hor J c R₀ N f o m false s k e γ))
end defs

variable {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E} {m : ℕ}

/-- **one bin** -/
theorem T3_eq [Fintype (Lab' b ε P hor d J c R₀ N)] (hD : D.Good) (h₂ : 2 ≤ d) (s s' : Bool) (k : Fin (m^2)) (e : Link d) (γ : HB d J) :
    T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e γ =
      Sb J ρ f l m k e γ * (Ww b ε P hor J c R₀ N f o m false s k e γ * Ww b ε P hor J c R₀ N f o m true s' k e γ) +
      ∑ a, co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) * (Ww b ε P hor J c R₀ N f o m false s k e γ * Ww b ε P hor J c R₀ N f o m true s' k e γ) +
      ∑ a, ∑ x, (f e x : ℂ) * (co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k e x) * Ww b ε P hor J c R₀ N f o m true s' k e γ +
        co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k e x) * Ww b ε P hor J c R₀ N f o m false s k e γ) +
      (Sb J ρ f l m k e γ * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ +
        ∑ a, co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ) +
      ∑ a, ∑ x, ∑ y, (f e x : ℂ) * ((f e y : ℂ) * co b ε P hor J c R₀ N ρ τ m s s' k a γ (s4 l m k e x y)) := by
  have um := u3_mem J m s s' k
  have R1 := read_Vc (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := cutO d ρ (bin J (m^2)))
    (τ := cutV b ε hor d τ (bin J (m^2))) hD h₂ um false (f e) 1 (p3 (d := d) (f e) (l e) k) rfl γ
  have R3 := read_Vc (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := cutO d ρ (bin J (m^2)))
    (τ := cutV b ε hor d τ (bin J (m^2))) hD h₂ um true (f e) 3 (p3 (d := d) (f e) (l e) k) rfl γ
  have W1 : Vc b ε P hor c R₀ N (f e) (u3 J m s s' k false) (um false) γ + -(o e:ℂ) = Ww b ε P hor J c R₀ N f o m false s k e γ := by
    unfold Ww; rw [Vt_in (f e) (pt_mem (Jpos J) _ _ _ _), ← sub_eq_add_neg]; rfl
  have W3 : Vc b ε P hor c R₀ N (f e) (u3 J m s s' k true) (um true) γ + -(o e:ℂ) = Ww b ε P hor J c R₀ N f o m true s' k e γ := by
    unfold Ww; rw [Vt_in (f e) (pt_mem (Jpos J) _ _ _ _), ← sub_eq_add_neg]; rfl
  unfold T3
  dsimp only
  rw [R1, R3, W1, W3]
  have B0 : V84Z.blk (p3 (d := d) (f e) (l e) k) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k) um)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) {0} = ∑ a, co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) := by
    rw [Sw.blk_one]
    change ∑ z, ptest k (l e) z * _ = _
    rw [ptest_sum, on_lab]; rfl
  have B1 : V84Z.blk (p3 (d := d) (f e) (l e) k) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k) um)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) {0,1} =
      ∑ a, ∑ x, (f e x : ℂ) * co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k e x) := by
    rw [Sw.blk_two _ (by decide)]
    change ∑ z, ptest k (l e) z * ∑ z', V84Z.row (f e) false z' * _ = _
    rw [ptest_sum, row_c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [on_lab, Finset.mul_sum]; rfl
  have B3 : V84Z.blk (p3 (d := d) (f e) (l e) k) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k) um)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) {0,3} =
      ∑ a, ∑ x, (f e x : ℂ) * co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k e x) := by
    rw [Sw.blk_two _ (by decide)]
    change ∑ z, ptest k (l e) z * ∑ z', V84Z.row (f e) true z' * _ = _
    rw [ptest_sum, row_c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [on_lab, Finset.mul_sum]; rfl
  have B4 : V84Z.blk (p3 (d := d) (f e) (l e) k) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u3 J m s s' k) um)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) {0,1,3} =
      ∑ a, ∑ x, ∑ y, (f e x : ℂ) * ((f e y : ℂ) * co b ε P hor J c R₀ N ρ τ m s s' k a γ (s4 l m k e x y)) := by
    rw [blk3]
    change ∑ z, ptest k (l e) z * ∑ z', V84Z.row (f e) false z' * ∑ z'', V84Z.row (f e) true z'' * _ = _
    rw [ptest_sum, row_c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [row_c, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [on_lab, Finset.mul_sum, Finset.mul_sum]; rfl
  rw [B0, B1, B3, B4]
  change Sb J ρ f l m k e γ * _ * _ + _ + _ + (Sb J ρ f l m k e γ + _) * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ + _ = _
  simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]
end FH.K9
#print axioms FH.K9.T3_eq
