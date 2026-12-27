/-
Package the established one-cube estimates for use at the zero field.
-/
import FH.Clip_NP_Lens_Face
import FH.Clip_NP_Inset_Mass
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

structure Basis {M : PM} {g : ℝ}
    (A : Finset M.Cell → M.Hist → M.Hist → Prop)
    (j : ℕ) (U : Pot M) (F : Fam M g) where
  mG : MeasurableSpace (ML M)
  Ki : M.Cb → M.Hist → ℕ
  ok : Finset M.Cell → ML M → Prop
  c : Cst
  C₅ : ℝ
  R₀ : ℝ
  md : Mod6 M mG Ki ok g A c C₅ R₀
  hc : c.Ok
  th : CN.ThU c C₅ R₀
  hk : OkC ok
  st : CN.StartS mG ok A c R₀ j U F
  big : 3000 ≤ R₀

variable {M : PM} {g : ℝ}
  {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {U : Pot M} {F : Fam M g} {L : Label M g} {j : ℕ} {x : M.Pt}
  {G : ML M} {Q : M.Cb} {n : ℕ} {q : Tr M n}
  (f : Basis A j U F)
local notation "Rj" => f.c.Rj f.R₀ j


abbrev Basis.Fit (L : Label M g) := CN.El f.mG f.ok A f.c f.R₀ j L
theorem Basis.fit (i : F.ι) (h : Elig (2^j) (F.lab i)) : f.Fit (F.lab i) :=
  CN.El.of f.md f.hc f.th f.st i h

theorem Basis.bigR : 3000 ≤ Rj := f.big.trans (Rj_ge0 f.hc f.th.h1 j)
theorem Basis.pos : 0 < Rj := Rj0 f.hc f.th.h1 _
theorem Basis.dy (k : ℕ) : ‖(0 : Fld)‖ ≤ f.c.del f.R₀ k :=
  (norm_zero : ‖(0 : Fld)‖ = 0).trans_le (del0 f.hc f.th.h1 k).le
theorem Basis.pre : CN.Pre5 f.mG f.ok A f.c f.R₀ j U F :=
  ⟨f.st.lab,f.st.pot,f.st.c17,f.st.B,f.st.okm⟩
theorem Basis.near (h : TC M x Rj Q) (i : U.ι) (e : ¬ Disjoint (U.sup i) (M.cells Q)) :
    U.sup i ⊆ M.B x (3 * Rj) := Inset.sup_in f.md f.hc f.th.h1 f.pre h i e
theorem Basis.sub (h : TC M x Rj Q) :
    M.cells Q ⊆ M.B x (3 * Rj) := Inset.cells_in f.md f.hc f.th.h1 h
theorem Basis.positive (h : TC M x Rj Q) {z} (hz : z ∈ M.B x (Rj/20)) :
    0 < M.depth Q z :=
  lt_of_lt_of_le (by linarith [h.s1,f.pos]) (h.deep z hz).2
theorem Basis.trials (x : M.Pt) (n : ℕ) :
    IsProbabilityMeasure (M.trLaw x Rj n) ∧ ∀ᵐ q ∂M.trLaw x Rj n, TCl x Rj q :=
  CN.tr_ok f.md f.hc f.th f.st _ _
theorem Basis.dnz (h : TC M x Rj Q) (ω : M.Hist) (G : ML M)
    (ha : M.adm g Q (M.ext Q ω G)) (hp : M.plain Q (M.ext Q ω G)) :
    Dint (g:=g) U 0 Q (M.ext Q ω G) ≠ 0 := by
  have e := CN.D_ratio f.md f.hc f.th f.st h ha hp ⟨ω,G,rfl⟩ f.hk (f.dy (j+1))
  intro z
  rw [z,zero_div,zero_sub,norm_neg,norm_one] at e
  norm_num at e
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Basis.dnz
