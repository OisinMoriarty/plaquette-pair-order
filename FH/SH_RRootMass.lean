/-
  At the root, test seven controls the overcount and test four
  controls the surcharges. Each root charge is used at most once
  across the whole recursion.
-/
import FH.SH_RMain
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {Csep T N L ζ m EL t rs : ℝ} {d : ℝ → ℝ}

open Finset

def bulk (P : Params) (s h EL : ℝ) (W : Box) (r : Record) (I : Finset Face) :=
  (1 + s ^ (2 * P.σ)) * (s^2 + badVol P h W r I) + EL

theorem root_mass (H : Setup Pal S.P c Q lam h δ x (Q.s ^ ζ))
    (n : Node Pal S.P c Q lam h x (Q.s ^ ζ) W r I u) (hS : MOk P₀ c S)
    (ht : RootTests S.P m (m * S.P.C₀) ζ EL t Q lam)
    (hm : 1 ≤ m) (hm' : m ≤ 2) (hEL : 0 ≤ EL) :
    mass S.P h (Q.s ^ ζ) (incidence S.P m Q.s) W r I ≤ bulkK P₀ * bulk S.P Q.s h EL W r I := by
  classical
  have hw : 0 < W.s := by linarith [H.size n]
  have hq := hw.trans_le n.root
  have hc := incidence_nn H.hd hm hq.le
  have he : ledger S.P 0 (overCost (Q.s ^ ζ) (incidence S.P m Q.s)) W r I ≤ EL := by
    refine (over_total n.near.1 hw n.feet hq.le n.raw _ hc).trans ?_
    unfold overCost
    rw [← sum_filter]
    exact ht.2.2.2
  have h1 : 1 + incidence S.P m Q.s ≤ (1 + 2 * |P₀.C₀|) * (1 + Q.s ^ (2*S.P.σ)) := by
    have hp : 0 < S.P.C₀ := H.hd.C0pos
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hp.le)
      (Real.rpow_nonneg hq.le (2*S.P.σ))
    rw [incidence,← hS.same.C₀,abs_of_pos hp]
    linarith only [hh,hp,Real.rpow_nonneg hq.le (2*S.P.σ)]
  have h2 := mul_le_mul h1 (basis_root H n hS) (basis_nn S.P h hw.le r I) (by positivity)
  have h3 := le_mul_of_one_le_left hEL (show 1 ≤ bulkK P₀ by linarith [bulkK_big P₀])
  rw [mass,bulk, mul_add (bulkK P₀)]
  refine add_le_add (h2.trans (le_of_eq ?_)) (he.trans h3)
  unfold bulkK
  ring

theorem root_clock_cost (H : Setup Pal P c Q lam h δ x (Q.s ^ ζ))
    (n : Node Pal P c Q lam h x (Q.s ^ ζ) W r I u) (hi : I.Nonempty)
    (ht : RootTests P m (m * P.C₀) ζ EL t Q lam)
    (hm' : m ≤ 2) (ht' : 0 < t) (rs : ℝ) :
    ∃ d, Charges (qAp P Q.s) lam.clock d ∧
      2 * Q.s ^ ζ * tally (fee d I) r ≤
        2 * (max rs (2 * Q.s ^ ζ) * Q.s ^ P.σ * t / Q.s) := by
  have hq : 0 < Q.s := by linarith [H.size n,n.root]
  have h3 := ht.2.1
  obtain ⟨d,hd,he⟩ := charges (show 0 ≤ qAp P Q.s from (Real.exp_pos _).le) h3.1.1
  have hh := root_tally hd h3.1.1 (n.clk hi)
  rw [he] at hh
  have hu := hh.trans ht.2.2.1
  refine ⟨d,hd,?_⟩
  calc
    _ ≤ max rs (2 * Q.s ^ ζ) * (m * Q.s ^ P.σ * t / Q.s) :=
      mul_le_mul (le_max_right _ _) hu (tally_nn hd.nn _ _) (by positivity)
    _ ≤ max rs (2 * Q.s ^ ζ) * (2 * Q.s ^ P.σ * t / Q.s) := by gcongr
    _ = _ := by ring

#print axioms root_mass
#print axioms root_clock_cost
end FH.QG.SH.R
