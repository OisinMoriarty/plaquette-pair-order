/-
INTERFACE of S1: prices under prev : ∀ j < k, NP.General.Good s j. Everything here is PROVED.
Namespace FH.RiskH.NP.Toll.

Toll_Energy   dens_meas    measurable on the subtype chosen s.g d J (not claimed on all histories)
              dens_ext     the density set to a constant off Fine is measurable on all histories
              erase        energy V G ω ≤ energy V ∅ ω + countE G / 4, Fine ω
              cell         ∑ over supports with z in the hull of ‖val a ω G 0‖ ≤ 7/80, any G, Fine ω
Toll_Marks    through      ∑_{X ∋ z} |Φ_k X ω mk| ≤ 1/40, all histories, all marks
              shift, graph_shift, zplain_cost
Toll_Present  Above, Below at Fine fillings only; Above.of, Below.of from the old ones
              same         change of the integrand off Fine under the kernel of a Fine record
              numerator, denominator     extra hypothesis Fine s.g e.2.2.1, as in NP.Part.C12On
Here          cell_sum     finite form of cell at no marks
              c12_fixed    the price of a presented graph with flags (Marked.c12_fixed)
-/
import FH.Toll_Present
import FH.Toll_Marks
import FH.Cut_Apply
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN FH.RiskH.NP.General FH.RiskH.Bridge Classical
open FH.RiskH.Marked (dens Presents Covers Fits prob unitPrice settle graph_lc inactive Interior)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ} {hor : Bool}
variable {V : CbB d J} {G : Finset (MkB d J)} {e : ExB d J}
variable {Γ : FHG.Graph} {ξ : FHG.ExtM} {C L : ℝ} {A : HB d J → ℝ≥0∞} {Fl : List FHG.Flag}

theorem cell_sum (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    (hor : Bool) (z : Pl d × Fin J) {ω : HB d J} (hω : Fine s.g ω.1)
    (T : Finset (s.S d J hor k).1.ι) (ht : ∀ a ∈ T, z ∈ hul ((s.S d J hor k).1.sup a)) :
    ∑ a ∈ T, ‖(s.S d J hor k).1.val a ω ∅ 0‖ ≤ 7/80 := by
  obtain ⟨h1,h2⟩ := cell hv prev hp hor z hω ∅
  refine le_trans ?_ ((h1.sum_le_tsum T fun a _ => ?_).trans h2)
  · exact (Finset.sum_congr rfl fun a ha => (if_pos (ht a ha)).symm).le
  · split_ifs <;> positivity

theorem c12_fixed (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    (lc : s.LC k) (hΛ : 0 ≤ s.q.Λ) (hC : s.q.Λ + 2 ≤ s.c.Ccl) (hc : s.c.ccl ≤ 1)
    (hl : s.R k ≤ V.1.s) (hr : V.1.s ≤ 2 * s.R k) (h : adC s.P s.g V.1 e)
    (hfe : Fine s.g e.2.2.1)
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) (hi : Interior V.1 G)
    (hu : Presents V G Γ) (he : FHGR.U.ExtOk ξ V.1 (rcB V.1 e))
    (ha : Above s k hor V G e Γ ξ C) (hb : Below s k hor V e ξ C)
    (hL : 0 ≤ L) (hA : Measurable A) (hf : Fits s V.1 Fl L)
    (ht : Covers V G e A (prob s V.1 (rcB V.1 e) Γ Fl)) :
    (∫⁻ ω : HB d J, dens s k hor V G ω * A ω ∂kerC s.P s.g V.1 G e) ≤
      (∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) * unitPrice s G L := by
  by_cases hr' : Realized (s.M d J hor) V e
  · exact settle hΛ hC hc hL hu.cnt (numerator hv prev hp h hfe hs hG hi hu ha hA ht)
      (zplain_cost hv prev _ _ _ hu.ok.noiso _ _)
      (graph_lc hv lc hl hr h hu he hf) (denominator hv prev hp h hfe hr' hb)
  · rw [inactive hor h.1 hi hr',lintegral_zero_measure]
    exact zero_le _

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.dens_meas
#print axioms FH.RiskH.NP.Toll.dens_ext
#print axioms FH.RiskH.NP.Toll.erase
#print axioms FH.RiskH.NP.Toll.cell_sum
#print axioms FH.RiskH.NP.Toll.through
#print axioms FH.RiskH.NP.Toll.zplain_cost
#print axioms FH.RiskH.NP.Toll.numerator
#print axioms FH.RiskH.NP.Toll.denominator
#print axioms FH.RiskH.NP.Toll.c12_fixed
