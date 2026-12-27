/-
H.8(a). A single support potential on the corrected torus. Take the
actual R6.valB test history and sum over all refined supports with the
prescribed hull. The real part is taken only after projection at zero.
-/
import FH.C86Z_Finite
import FH.R6_Pref

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.C FH.W13

theorem project_fibre {M : PM} {U : Pot M} {α : Type} [Fintype α] [Finite U.ι]
    {P : PotJ α U} {y : C.Fld} (h : P.Proj y) (pick : U.ι → Prop) (ω : M.Hist) (G : ML M) :
    (Jet.zeroProbe (fibre P pick ω G)).re =
      ∑' a, if pick a then (U.val a ω G y).re else 0 := by
  letI := Fintype.ofFinite U.ι
  rw [fibre, zero_sumJ, Complex.re_tsum (hasSum_fintype _).summable]
  refine tsum_congr fun a => ?_
  split
  · rw [h]
  · simp

namespace Physical
open FH.PA FH.PB FH.R6 FH.HI FH.AR
open FHG hiding Fld C17

variable {D : Local} (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)
  (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
  (τ : ℝ → (Ysy b q.ε hor d).V → E → ℂ) (k : ℕ) (p : Coord T (Pl d) E → ℂ)

def valJet (X : Finset (Pl d × Fin J)) (Pr : HB d J → Prop) (G : Finset (MkB d J)) :
    Jet (Coord T (Pl d) E) :=
  if w : ∃ γ : HB d J, Pr γ then
    fibre (torus b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ r ρ τ
      (cq cst F q) q.R₀ k p).pot
      (fun a => hul (d := d) (J := J) ((R6.stB D b cst F q μ m d J hor 0 k).1.sup a) = X)
      w.choose G
  else 0

theorem project_val (X Pr G) :
    (Jet.zeroProbe (valJet b cst F q μ m hor d J r ρ τ k 0 X Pr G)).re =
      R6.valB D b cst F q μ m d J k hor 0 0 X Pr G := by
  haveI := finite_pot b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ (cq cst F q) q.R₀ k
  unfold valJet R6.valB
  split
  · refine (project_fibre (torus_proj b q.ε (Pm' D F q μ m) hor d J
      (cq cst F q).κ r ρ τ (cq cst F q) q.R₀ k).1 _ _ _).trans (tsum_congr fun a => ?_)
    split_ifs <;> rfl
  · simp

variable {b cst F q μ m hor d J r ρ τ k p}

theorem fixed_val (hD : D.Good)
    (hi : Ready b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ r ρ τ (cq cst F q) q.R₀ k p)
    (w : T → ℂ) (X Pr G) :
    Fixed density w (valJet b cst F q μ m hor d J r ρ τ k p X Pr G)
      (valJet b cst F q μ m hor d J r ρ τ k (translate density p w) X Pr G) := by
  unfold valJet
  split
  · exact full_fixed hD hi w _ _ _
  · exact Ward.zero _ _ 0

end Physical

#print axioms project_fibre
#print axioms Physical.project_val
#print axioms Physical.fixed_val
end FH.C86Z
