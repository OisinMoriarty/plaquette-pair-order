/-
FH.F4_Press: (D1) lower tie with the pure pressure, directly from the
open-supremum pressure of the state. The rectangular energy inequality
is tested on larger and larger tori tiled by that fixed rectangle.
Comparison uses the zero marked potential and the existing torus opening
estimate KQ.tor_low. No regularity of the volume dependence is needed.
-/
import FH.F4_Trace
open Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F4
open FH.HI FH.HR FH.HX FH.HX.Pm

theorem zero_marked {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : FHGR.U.PotOkM e (fun _ _ _ => 0) where
  reads := fun _ _ _ _ _ _ _ => rfl
  norm := ⟨fun _ => 0, by simp, fun _ _ _ => by simpa using h0⟩
  small := h1
  periods := by intros; rfl
  rev := by intros; rfl
  refl := by intros; rfl
  nopin := by intros; rfl
  meas := by intros; exact measurable_const
  empty := by intros; rfl
  conn := by intros; rfl

/-- A lower bound per volume along all tori of a given rectangular period. -/
theorem periodic_lower (P : Params) {A a B b L : ℕ} [NeZero L] (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : A * a = L) (h' : B * b = L) (hA : 2 ≤ A) (hB : 2 ≤ B) (h4 : 4 ≤ L) (eL : Even L) :
    ENNReal.ofReal (Real.exp ((-(2 * P.τ * FHG.minE (Hr (oS a b))) / (a * (b:ℝ)) + P.τ * P.μ) * (L:ℝ)^3)) ≤
    FHG.Zper P 0 (FHG.Fld.of 0) (fun _ _ _ => 0) L L := by
  have a0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have b0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have l0 : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ar : (A:ℝ) * a = L := by exact_mod_cast h
  have br : (B:ℝ) * b = L := by exact_mod_cast h'
  have pr : (A:ℝ) * B = (L:ℝ)^2 / ((a:ℝ) * b) := by
    rw [eq_div_iff (by positivity)]
    calc _ = (A:ℝ) * a * (B * (b:ℝ)) := by ring
      _ = _ := by rw [ar, br, pow_two]
  have r := tor_tile h h' hA hB (by omega)
  rw [pr] at r
  have rate := mul_le_mul_of_nonneg_left r (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_pos P.hτ l0).le)
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (tor_exp P eL h4)
  unfold Nn
  calc
    _ = -(2 * (P.τ * L) * (((L:ℝ)^2 / (a * (b:ℝ))) * FHG.minE (Hr (oS a b)) - P.μ / 2 * (L:ℝ)^2)) := by ring
    _ ≤ _ := by linarith

/-- Pick a large enough side divisible by both rectangle lengths.
The side-to-volume ratio kills the surface term before taking the limit. -/
theorem large_period {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) (C : ℝ) :
    ∃ (M A B : ℕ), k ≤ M ∧ 1 ≤ M ∧ 2 ≤ A ∧ 2 ≤ B ∧ A * a = b₀ * M ∧ B * b = b₀ * M ∧
    4 ≤ b₀ * M ∧ Even (b₀ * M) ∧ C ≤ (b₀ : ℝ) * M := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let m := n + k + 1
  have m1 : 1 ≤ m := by unfold m; omega
  have z : 4 ≤ b₀ := by norm_num [b₀]
  have q : 4 ≤ b₀ * m := z.trans (Nat.le_mul_of_pos_right _ m1)
  have mm : m ≤ m * a * b := (Nat.le_mul_of_pos_right m ha).trans (Nat.le_mul_of_pos_right _ hb)
  have mp : m ≤ b₀ * (m * a * b) := mm.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨m * a * b, b₀ * m * b, b₀ * m * a, le_trans (by unfold m; omega) mm, m1.trans mm,
    le_trans (by omega) (Nat.le_mul_of_pos_right (b₀ * m) hb), le_trans (by omega) (Nat.le_mul_of_pos_right (b₀ * m) ha),
    by ring, by ring, z.trans (Nat.le_mul_of_pos_right _ (m1.trans mm)), (show Even b₀ from ⟨128, by rfl⟩).mul_right _, hn.le.trans ?_⟩
  exact_mod_cast le_trans (show n ≤ m by unfold m; omega) mp

/-- Lower pressure tie. Only the upper half of PresOk is needed. -/
theorem ptie_of_pres {P₀ : Params} {c : DConst} {S : State} {str : ℝ}
    (s0 : 0 ≤ str) (hS : StateOk P₀ c S) (hp : DR.PresOk str S)
    (pot : ∃ Φ, KQ.Sup S Φ) : PTie S.P (1 + P₀.τ * c.cμ) := by
  intro a b ha hb
  have a0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have b0 : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [← div_le_iff₀ (by positivity)]
  set u := -(2 * S.P.τ * FHG.minE (Hr (oS a b))) / ((a:ℝ) * b)
  have hμ := mul_le_mul_of_nonneg_left (abs_le.1 hS.mu).1 S.P.hτ.le
  suffices v : u + S.P.τ * S.P.μ ≤ S.P.p + S.P.ε₀ by
    rw [← hS.same.τ]; nlinarith
  by_contra! hh
  set δ := (u + S.P.τ * S.P.μ - (S.P.p + S.P.ε₀)) / 3 with hδ
  have δp : 0 < δ := by linarith
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hp δ δp)
  obtain ⟨M, A, B, hM, m1, hA, hB, ra, rb, m4, me, hm⟩ :=
    large_period ha hb k ((56 + 4224 * S.P.τ) / δ)
  haveI : NeZero (b₀ * M) := ⟨by omega⟩
  obtain ⟨Φ, hΦ⟩ := pot
  obtain ⟨β, hb1, hb2⟩ := hS.pot.norm
  have x := (hk M hM).2
  rw [KQ.cb_vol m1] at x
  have f := KQ.tor_low hS.pot hΦ (zero_marked hS.eps hS.pot.small) (B := S.P.ε₀)
    ⟨β, fun X h => by rw [zero_sub, abs_neg]; exact hb1 X h, hb2⟩ s0 m1 (b := 0)
    (by change FHG.n3 0 ≤ 1; simp [FHG.n3]) x (periodic_lower S.P ha hb ra rb hA hB m4 me)
  change (u + S.P.τ * S.P.μ) * (((b₀ * M : ℕ) : ℝ)^3) ≤ _ at f
  rw [Nat.cast_mul] at f
  have hv : 0 < (b₀:ℝ) * M := by exact_mod_cast (show 0 < b₀ * M by omega)
  have s := mul_le_mul_of_nonneg_right ((div_le_iff₀ δp).1 hm) (sq_nonneg ((b₀:ℝ) * M))
  have c0 := mul_pos δp (pow_pos hv 3)
  linarith only [s, f, show (u + S.P.τ * S.P.μ - (S.P.p + S.P.ε₀)) * ((b₀:ℝ) * M)^3 = 3 * δ * ((b₀:ℝ) * M)^3 by rw [hδ]; ring, c0]

/-- KQ.In16.f8 without a separate tie assumption. -/
theorem f8_press [FHGR.U.Item3] {P₀ : Params} : ∃ Cb > 0, ∀ (c : DConst) (Ok : State → ℝ → Prop),
    0 ≤ c.cμ → 0 ≤ c.str → (∀ S D, StateOk P₀ c S → Ok S D → ∃ Φ, KQ.Sup S Φ) →
    (∀ S D, Ok S D → DR.PresOk c.str S) → KQ.F8c P₀ c Ok Cb := by
  obtain ⟨Cb, hC, H⟩ := f8_of (P₀ := P₀)
  refine ⟨Cb, hC, fun c Ok hμ hs pot pres => ?_⟩
  have hτ := P₀.hτ
  exact H c Ok (1 + P₀.τ * c.cμ) hμ (by positivity) pot
    (fun S D hS hO => ptie_of_pres hs hS (pres S D hO) (pot S D hS hO)) Cb le_rfl
end FH.F4
#print axioms FH.F4.ptie_of_pres
#print axioms FH.F4.f8_press
