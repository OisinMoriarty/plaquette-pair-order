/-
  Marked pressure on blocks for any additive field with a classification into constant and charged cells.
-/
import FH.SH_WCharges
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {σ V A C : ℝ}

theorem Profile.cut (f : Profile c.P F σ) (h : Paper rk c) (hf : AddVert F) (hm : IsMeas F)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hq : Large Q (mesh n)) (hs : (mesh n:ℝ) ≤ s)
    (hz : ∀ U, Block U (mesh n) → Bound rk c G F U (mesh n) (f.expense A B C n U)) :
    Bound rk c G F Q s (toll c.P * (Q.vol/(mesh n:ℝ)) + f.expense A B C n Q) := by
  obtain ⟨p⟩ := panel (mesh_one n) hq
  refine (p.bound h hf hm (mesh_one n) hs (x:=fun i => f.expense A B C n (p.B i))
    (fun i hi => hz _ (p.block i hi))).mono ?_
  exact add_le_add le_rfl (f.expense_sub ha hc n p)

def chargesC (X : FHG.Fix3) (Cs ps C₀ K V : ℝ) :=
  256 * bottomC X Cs ps V + 2 * (toll X.X.P₀ + trim X C₀ K)

theorem Setup.blocks (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) (hb : 0 < Cb)
    (f : Profile c.P F X.σ) (hf : AddVert F) (hm : IsMeas F) (v : 0 ≤ V) (hv : Ceiling F V) :
    ∀ n, (mesh n:ℝ) ≤ w → ∀ U, Block U (mesh n) → Bound rk c G F U (mesh n)
      (f.expense (quad X Cb C₀ K) (trim X C₀ K) (chargesC X Cs ps C₀ K V) n U) := by
  have ha := (quad_pos h.ok hb h.c0 h.k1).le
  have hs : 0 ≤ X.σ := h.ok.x.g11.1.le
  have h₁ := (trim_pos h.ok h.c0 h.k1).le
  have h₂ := bottomC_nn X hc ps v
  have ht := toll_nn c.P
  have ho : chargesC X Cs ps C₀ K V =
      256 * bottomC X Cs ps V + 2 * (toll c.P + trim X C₀ K) := by rw [h.toll_eq];rfl
  have h₃ : 0 ≤ chargesC X Cs ps C₀ K V := by rw [ho]; positivity
  have stop : ∀ n, (mesh n:ℝ) ≤ w → ∀ U, Block U (mesh n) →
      (∃ b, n3 b ≤ 1 ∧ Flat c.P F U b ∧ n3 b^2 * U.vol ≤ f.e U) →
      Bound rk c G F U (mesh n)
        (f.expense (quad X Cb C₀ K) (trim X C₀ K) (chargesC X Cs ps C₀ K V) n U) := by
    intro n hw U hU he
    obtain ⟨b,hb,hh,hb'⟩ := he
    have hi := (mesh_one n)
    have h0 : (mesh 0:ℝ) ≤ mesh n := by exact_mod_cast mesh_mono (Nat.zero_le _)
    exact (hh.bound ((h.smaller (zero_lt_one.trans_le hi) hw).constant h0 le_rfl hU.lg hb G)).mono
      (f.fixed ha h₃ hb')
  intro n
  induction n with
  | zero =>
    intro hw U hU
    rcases f.test 0 U hU with h'|h'
    · exact stop 0 hw U hU h'
    · exact (h.minimum hc hv ((mesh_one 0).trans hU.lg.2.2)).mono
        (f.stop ha h₁ h₂ (by linarith) hs h')
  | succ n ih =>
    intro hw U hU
    rcases f.test (n+1) U hU with h'|h'
    · exact stop (n+1) hw U hU h'
    have hle : (mesh n:ℝ) ≤ mesh (n+1) := by exact_mod_cast mesh_mono (Nat.le_succ n)
    have lg : Large U (mesh n) :=
      ⟨hle.trans hU.lg.1,hle.trans hU.lg.2.1,hle.trans hU.lg.2.2⟩
    exact (f.cut h.paper hf hm ha h₃ lg hle (ih (hle.trans hw))).mono
      (f.advance hs h₁ (by linarith) h')

#print axioms Setup.blocks
end FH.QG.SH.MF
