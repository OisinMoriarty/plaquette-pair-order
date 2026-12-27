/-
Uniform domination in the auxiliary mark law. The bound is evaluated at
the single limit exterior. The moving exterior need only have the same
total mass at the prescribed marks, with no estimate on the exterior.
-/
import FH.Clip_NP_Lens_Aux
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

variable {M : PM} {g : ℝ}
  {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {U : Pot M} {F : Fam M g} {L : Label M g} {j : ℕ} {x : M.Pt}
  {G : ML M} {Q : M.Cb} {n : ℕ} {q : Tr M n}
  (f : Basis A j U F)
local notation "Rj" => f.c.Rj f.R₀ j

variable {f} (t : Test f L)

def SameMass (M : PM) (g : ℝ) (Q : M.Cb) (e e' : M.Ext) : Prop :=
  ∀ G, (∀ z ∈ G, 0 < M.depth Q (M.mcell z)) →
    M.ker g Q G e' Set.univ = M.ker g Q G e Set.univ

include t in
theorem Test.mass {e : M.Ext} (hq : TC M L.anchor Rj Q) (ha : M.adm g Q e)
    (hp : M.plain Q e) (θ : L.Θ) (ok : f.ok L.S (L.marks θ.1)) :
    M.ker g Q (L.marks θ.1) e Set.univ ≤ KK f.c g Q e := by
  have sub : L.S ⊆ M.cells Q := fun z hz => (hq.deep _ (t.fit.S hz)).1
  refine le_trans ?_ (CN.intK f.md f.hc f.th f.st hq ha hp (L.marks θ.1)
    (.inr (f.hk.mono _ _ _ sub ok)) (fun z hz =>
      hq.deep _ (t.fit.S (t.fit.o.inside _ z hz))))
  calc _ = ∫⁻ _ω, (1:ℝ≥0∞) ∂M.ker g Q (L.marks θ.1) e := by simp
       _ ≤ _ := lintegral_mono fun _ => ENNReal.one_le_ofReal.mpr
         (Real.one_le_exp (Nat.cast_nonneg _))

theorem Test.inner {e e' : M.Ext} (hq : TCl L.anchor Rj q) (i : Fin n)
    (ha : M.adm g (q.2 i) e) (hp : M.plain (q.2 i) e) (he : SameMass M g (q.2 i) e e')
    {θ : L.Θ} (ht : Gd L t.gd θ) :
    ‖t.r q i e' θ‖ ≤ f.E * L.A * (KK f.c g (q.2 i) e).toReal := by
  haveI := f.md.mx.kfin (q.2 i) (L.marks θ.1) e'
  have pos := mul_nonneg (Real.exp_pos (8*f.c.Cv*Rj^3)).le t.fit.o.A0
  by_cases ok : f.ok L.S (L.marks θ.1)
  · refine (norm_integral_le_of_norm_le_const
      (ae_of_all _ (t.size hq i ht))).trans (mul_le_mul_of_nonneg_left ?_ pos)
    rw [measureReal_def,he _ (t.deep (hq i) θ)]
    exact ENNReal.toReal_mono (CN.KKtop f.md f.hc f.th f.st (hq i) ha hp)
      (t.mass (hq i) ha hp θ ok)
  · have hz (ω : M.Hist) : t.h ((ω,L.marks θ.1),θ) = 0 := by
      rw [← t.eq _ ht.1 _ ht.2]
      exact by_contra fun h => ok (t.fit.k.1 ω _ _ _ _ h)
    simp only [Test.r, NIh, hz, mul_zero, zero_mul, integral_zero, norm_zero]
    exact mul_nonneg pos ENNReal.toReal_nonneg

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Test.inner
