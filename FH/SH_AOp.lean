/-
  Operation A from bounded-size kernels. All lower-bound tests at
  regular descendants are at strictly smaller size. No informal
  D.8 decomposition or terminal count is assumed.
-/
import FH.SH_ARoot
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P P₀ : Params} {c : DConst} {Pal : Palette}
    {s a L K Cm : ℝ}

theorem loss_root (hp : SameFixed P₀ P) (hCm : 0 ≤ Cm) (hK : 0 ≤ K)
    (hs : 1 ≤ s) (L a : ℝ) :
    loss P K (width Cm s) L a s univ ≤
    errA P (factor + 6 * extra P₀.σ) 0 (6 * delay P₀ K * (Cm + 5)) L a s := by
  have hcard : (univ : Finset Face).card = 6 := by decide
  have h0 := delay_nn P₀ hK
  have ha := area_one_le hs
  have hb := mul_le_mul_of_nonneg_left (log_width hCm hs)
    (show 0 ≤ 6 * delay P₀ K * area s by
      have : 0 ≤ area s := by linarith only [ha]
      positivity)
  rw [loss, hcard, delay_le hp, Wc, errA, hp.σ]
  push_cast
  unfold area at hb ⊢
  linarith only [hb]

theorem op_a_of_short (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (ht : ∀ k, KOk P₀ c k → ∀ R, (P₀.B:ℝ) ≤ R → ∃ K, 0 ≤ K ∧ Short P₀ (c.kk k) Pal R K) :
    OpA_19Q P₀ c Pal := by
  by_cases hp : 0 < P₀.σ ∧ 0 < c.hstar
  swap
  · refine ⟨1,one_pos,1,one_pos,fun _ _ _ _ => ⟨0,0,0,le_rfl,le_rfl,
      fun S hS _ => absurd ⟨?_,hS.d1.hspos⟩ hp⟩⟩
    rw [← hS.same.σ]
    exact hS.exp.σpos
  have he := extra_pos hp.1
  have hf := factor_pos
  refine ⟨factor + 6 * extra P₀.σ, by positivity, allowance c, allow_pos hp.2, ?_⟩
  intro k hk Cm hCm
  let R := stop P₀.B (c.kk k) Cm
  obtain ⟨K,hK,hT⟩ := ht k hk R (stop_B _ _ _)
  have hd := delay_nn P₀ hK
  refine ⟨0,6 * delay P₀ K * (Cm + 5),start Pal P₀.B R,le_rfl,by positivity,?_⟩
  intro S hS hE Q lam a L ext hQ hB hw hext hI ha0 ha hL hRat
  have hfS : Pal.Fits S.P.B := by rw [hS.same.B]; exact hfit
  have hnS : 2 * (S.P.B^2 + 16) ≤ Pal.N := by rw [hS.same.B]; exact hnum
  have hkS : KOk S.P (c.kk k) (c.kk k).k₀ := by
    rw [KOk, hS.same.B]
    exact hk
  have h1 : 1 ≤ Q.s := by linarith [B8 hS.d1]
  have hR : R = stop S.P.B (c.kk k) Cm := by rw [hS.same.B]
  rw [← hS.same.B] at hw
  rw [hR] at hw hT
  have H := setup hS.d1 hkS hfS hnS hI hCm ha0 ha hQ hw
  have n := root H hI hQ ((le_max_left _ _).trans hw)
  exact weaken (loss_root hS.same hCm hK h1 L a)
    (H.bound hS hE hK hT (by linarith) hRat n (Or.inr ⟨.x1lo,mem_univ _⟩) hext)

#print axioms op_a_of_short
end FH.QG.SH.A
