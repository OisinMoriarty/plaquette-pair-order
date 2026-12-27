/-
Iteration to a prescribed common nominal side. We keep every child and account for every interface.
-/
import FH.L8_Split
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

variable {P₀ : Params} {S : State} {ext : Ext} {A : ℝ}

def e8 (j : ℕ) : Fin (8^(j+1)) ≃ V8 × Fin (8^j) :=
  (Fintype.equivFinOfCardEq (by simp [pow_succ]; ring)).symm

theorem e8_sum (j : ℕ) (f : V8 → Fin (8^j) → ℝ) :
    ∑ i, f (e8 j i).1 (e8 j i).2 = ∑ v, ∑ k, f v k := by
  have e := Equiv.sum_comp (e8 j) (fun p => f p.1 p.2)
  rwa [Fintype.sum_prod_type] at e

theorem e8_sum' (j : ℕ) (x : Fin (8^(j+1)) → ℝ) :
    ∑ v, ∑ k, x ((e8 j).symm (v,k)) = ∑ i, x i := by
  have e := Equiv.sum_comp (e8 j).symm x
  rwa [Fintype.sum_prod_type] at e

theorem new_side (j : ℕ) (v : V8) : (QG.ch Q v).s / 2 ^ j = Q.s / 2 ^ (j+1) := by
  rw [ch_s, pow_succ]; field_simp

theorem iterate (hS : MOk P₀ c S) (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (hN : Near c Q) (he : ext.ok Q lam) (reg : Regular Pal S.P Q lam a)
    (ha : ∀ g, |a g| ≤ A + 300 / Q.s ^ 2) (hA : A ≤ 1 / 128)
    (j : ℕ) (hs : (S.P.B : ℝ) ≤ Q.s / 2 ^ j) :
    ∃ (W : Fin (8^j) → Box) (r : Fin (8^j) → Record) (u : Fin (8^j) → Face → ℝ),
      ∑ i, (W i).vol = Q.vol ∧
      (∀ i, Near c (W i) ∧ (W i).s = Q.s / 2 ^ j ∧
        (∀ g, |u i g| ≤ A + 300 / (Q.s / 2 ^ j) ^ 2) ∧ Regular Pal S.P (W i) (r i) (u i)) ∧
      ∀ x : Fin (8^j) → ℝ, (∀ i e, Ext.ok (W i) (r i) e → lower (x i) (Zfree S 0 e (W i) (r i))) →
        lower (∑ i, x i - (cost P₀ Pal + 1) * (Q.s ^ 2 * (2 ^ j - 1))) (Zfree S 0 ext Q lam) := by
  classical
  induction j generalizing Q lam a ext with
  | zero =>
    refine ⟨fun _ => Q, fun _ => lam, fun _ => a, by simp,
      fun i => ⟨hN, by simp, by simpa using ha, reg⟩, fun x hx => ?_⟩
    simpa using hx 0 ext he
  | succ j ih =>
    have B8 := B8 hS.d1
    have hh : 2 * (S.P.B : ℝ) ≤ Q.s := by
      rw [le_div_iff₀ (by positivity), pow_succ] at hs
      have t : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) S.P.B)]
    obtain ⟨r,u,vol,kid,join⟩ := split hS hfit hnum hN he reg ha hA hh
    have sub := fun v => ih (kid v).1 (ext := .open_) (lam := r v) trivial
      (kid v).2.1 (kid v).2.2 (by rw [new_side]; exact hs)
    choose W R U hvol ok low using sub
    refine ⟨fun i => W (e8 j i).1 (e8 j i).2, fun i => R (e8 j i).1 (e8 j i).2,
      fun i => U (e8 j i).1 (e8 j i).2, ?_, ?_, fun x hx => ?_⟩
    · rw [e8_sum j (fun v k => (W v k).vol)]
      exact (Finset.sum_congr rfl (fun v _ => hvol v)).trans vol
    · intro i
      have z := ok (e8 j i).1 (e8 j i).2
      rwa [new_side] at z
    · let y := fun v => (∑ k, x ((e8 j).symm (v,k))) -
        (cost P₀ Pal + 1) * ((QG.ch Q v).s ^ 2 * (2 ^ j - 1))
      have child : ∀ v, lower (y v) (Zfree S 0 .open_ (QG.ch Q v) (r v)) := fun v => by
        refine low v (fun k => x ((e8 j).symm (v,k))) (fun k e => ?_)
        have z := hx ((e8 j).symm (v,k)) e
        simpa only [Equiv.apply_symm_apply] using z
      have sum : ∑ v, y v - (cost P₀ Pal + 1) * Q.s ^ 2 =
          ∑ i, x i - (cost P₀ Pal + 1) * (Q.s ^ 2 * (2 ^ (j + 1) - 1)) := by
        unfold y
        simp only [ch_s, Finset.sum_sub_distrib, e8_sum', Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [pow_succ (2:ℝ) j]; ring
      rw [← sum]
      exact join y child

end FH.L8
#print axioms FH.L8.iterate
