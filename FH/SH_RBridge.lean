/-
  The direct dyadic route at a common choice of k and Df0.
  This only uses the three geometric, macroscopic and periodic inputs
  still required in D.17 beyond the record theorem and the J16 bounds.
-/
import FH.SH_ROpB
import FH.SH_RD17
import FH.SH_RD17pp
import FH.SH_RD20
import FH.L8_Final
import FH.M8_Final
import FH.X_D14
import FH.QF_Final
import FH.K_D15
import FH.K_Net
import FH.K_D16
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {G : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- D.14 with only its cited record estimate beyond the constants. -/
theorem D_14_direct (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    (hσ : 0 < P₀.σ) (hcP : ∃ qP, CPis c qP) (hrec : K.Rec_13 A G P₀ c) :
    D_14_19 A G P₀ c Pal :=
  X.D_14_of_citations hcP (M8.d7c hfit hnum ht)
    (L8.core_loc hfit hnum (ht.trans (by norm_num))) (op_a19 hfit hnum)
    (op_b19 hfit hnum hc ht) (K.d1013_of hrec) (K.d15 (by positivity))
    (QF.fill14 _ _ _ hfit (by omega))

/-- A common choice for D.14, D.20 and the implication used for D.17. -/
theorem partD_direct (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    (hσ : 0 < P₀.σ) (hcP : ∃ qP, CPis c qP) (hrec : K.Rec_13 A G P₀ c) :
    ∃ k, KOk P₀ c k ∧ ∃ Df0,
      let Ok := OkAt G c k Df0
      DR.D_14g A P₀ (c.kk k) Pal Ok ∧ DR.D_20g A P₀ (c.kk k) Ok ∧
      (∀ cper > 0, ∀ Cq, K.J16 A P₀ (c.kk k) Ok cper Cq →
        X.D_17'c A P₀ (c.kk k) Ok → X.Core_shell17 A P₀ (c.kk k) Pal Ok →
        DR.D_17''g A P₀ (c.kk k) Pal Ok ∧ (Field17 → DR.D_17g A P₀ (c.kk k) Ok)) := by
  obtain ⟨k,hk,Df0,h14⟩ := (D_14_direct hfit hnum hc ht hσ hcP hrec).toDR
  have hm : ∀ S D, OkAt G c k Df0 S D → DR.MeasOk S.Φ := fun _ _ h => h.meas
  refine ⟨k,hk,Df0,h14,D_20_direct (c := c.kk k) hm hfit hnum hc ht h14,?_⟩
  intro cper hp Cq hj h17' hs
  have h16 := K.d16_of hm hp hj
  have h17 := X.D_17''_direct (c := c.kk k) hfit hnum hc ht hcP hm h14
    ⟨cper,hp,Cq,Cq,h16⟩ h17' hs
  exact ⟨h17,D_17_direct (c := c.kk k) hm hfit hnum hc ht h14 h17 hp h16⟩

#print axioms D_14_direct
#print axioms partD_direct
end FH.QG.SH
