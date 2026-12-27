/-
FH.Gc7_Num. The marked comparison and the complete tail with negligible absolute cost relative to the unmarked lower bound.
-/
import FH.Gc7_Near
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
theorem tag_dom (hμ : |P.μ| ≤ 2) (hν : |P.ν| ≤ 6) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hy : y.nm ≤ 1/24) (hh : ∀ x, |FHG.PhiOnM Φ Q ext G.marks x| ≤ 3*Q.vol)
    (hf : fee Q G Fl g y.vec ≤ E Q.vol)
    (lam : Record) (rk : FHG.RankRule) (H : ℝ≥0∞) (e : FHG.Flag)
    (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) :
    marked rk P g y.vec Φ ext Q lam G H Fl e (FHG.skewF y) n ev ts ≤
      E Q.vol * major (boosted P) 49 Q y.vec ev := by
  simp only [marked]
  refine mul_le_mul' hf ((mul_le_of_le_one_right (zero_le _) (bounded _ _ _ _ _ _ _ _ _)).trans ?_)
  by_cases k : weight P g y.vec (FHG.PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi
      (FHG.presG Q lam G) ts ev = 0
  · rw [k,zero_mul];exact zero_le _
  exact Sc7.priced_path hμ hν hg hg1 (le_trans hy (by norm_num)) hh k

theorem numerator (hμ : |P.μ| ≤ 2) (hν : |P.ν| ≤ 6)
    (g0 : 0 ≤ g) (g1 : g ≤ 1) (hy : y.nm ≤ 1/24) (hr : FHGR.RkCh rk)
    (hg : FHG.GraphOk Q G) (ch : ∀ i, 1 ≤ (G.edge i).charge)
    (dl : Q.s ^ (-P.δ) ≤ 1) (r1 : 1 ≤ r) (flags : FHG.FlagsOk P r Q.s Q Fl)
    (h : Change Q lam.wlo lam.whi (FHG.presG Q lam G) (FHG.PhiOnM Φ Q ext G.marks)
      (FHG.PhiOnM U Q ext G.marks) (FHG.nSrc Q G) C)
    (hh : ∀ x, |FHG.PhiOnM Φ Q ext G.marks x| ≤ 3*Q.vol)
    (a : y.nm * (10*R + 8*Q.vol) ≤ 1)
    {Z : ℝ≥0∞} (hl : E S ≤ Z) (hv : allowance P Q - R ≤ -u^3 + S)
    (H : ℝ≥0∞) (e : FHG.Flag) :
    FHG.Zw rk P g y.vec Φ ext Q lam G H Fl
        (fun fl => FHG.skewF y fl * e.prob rk P H ⟨Q,lam,G,fl,false⟩) ≤
      E (C+1) * FHG.Zw rk P (g*Real.exp 1) 0 U ext Q lam (FHGR.lowG G) H Fl
        (fun fl => e.prob rk P H ⟨Q,lam,FHGR.lowG G,fl,false⟩) + E (-(u^3)) * Z := by
  rw [← total,← total_ref]
  have hb := (Tm7.fields (le_trans hy (by norm_num))).1
  refine (truncate P R hb _ (tag_dom hμ hν g0 g1 hy hh
    (fee_bound hg hy g0 g1 ch dl r1 flags) lam rk H e)).trans (add_le_add
      (fewer hν hy hr hg h a g H Fl e) ?_)
  exact (E_le hv).trans ((BP.E_add _ _).le.trans (mul_le_mul_left' hl _))
#print axioms tag_dom
#print axioms numerator
end FH.Gc7
