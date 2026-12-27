/-
  Apply the marked pressure recursion with two stopping rules.
  Outside the selected rectangles the constant-field bound applies.
  Inside, the reduced activity pays the added scalar volume term.
-/
import FH.I17_Control
import FH.I17_Board
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {p M V : ℝ} {y : Ev} {ℓ : List Ev}

variable {n : ℕ} {σ D C : ℝ} {F' : Tilt G}

theorem panel_cut (f : Profile c.P F' σ) (h : Paper rk c) (hf : AddVert F) (hm : IsMeas F)
    (ha : 0 ≤ D) (hc : 0 ≤ C) (hq : Large Q (mesh n)) (hs : (mesh n:ℝ) ≤ s)
    (hz : ∀ U, Block U (mesh n) → Bound rk c G F U (mesh n) (f.expense D K C n U)) :
    Bound rk c G F Q s (toll c.P * (Q.vol/(mesh n:ℝ)) + f.expense D K C n Q) := by
  obtain ⟨p⟩ := panel (mesh_one n) hq
  refine (p.bound h hf hm (mesh_one n) hs (x:=fun i => f.expense D K C n (p.B i))
    (fun i hi => hz _ (p.block i hi))).mono ?_
  exact add_le_add le_rfl (f.expense_sub ha hc n p)

set_option maxHeartbeats 500000 in
theorem blocks (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) (hb : 0 < Cb)
    (t : Boxes ι) (hz : ∀ i ∈ t.I, t.z i = 0)
    (hv : Ceiling (damp c.P G t.b (cover t) p M) V) (v : 0 ≤ V)
    (hp : cycle c.P V + Real.exp (-M) * (4224 * c.P.τ) ≤ c.P.p) (hr : w < c.r₀) :
    ∀ n, (mesh n:ℝ) ≤ w → ∀ U, Block U (mesh n) →
      Bound rk c G (damp c.P G t.b (cover t) p M) U (mesh n)
      ((t.profile X.σ (fits c.P G hz)).expense (FH.QG.SH.MF.quad X Cb C₀ K) (trim X C₀ K)
        (chargesC X Cs ps C₀ K V) n U) := by
  let f := t.profile X.σ (fits c.P G hz)
  let F := damp c.P G t.b (cover t) p M
  have ha := (quad_pos h.ok hb h.c0 h.k1).le
  have hs : 0 ≤ X.σ := h.ok.x.g11.1.le
  have h₁ := (trim_pos h.ok h.c0 h.k1).le
  have h₂ := bottomC_nn X hc ps v
  have ht := toll_nn c.P
  have ho : chargesC X Cs ps C₀ K V =
      256 * bottomC X Cs ps V + 2 * (toll c.P + trim X C₀ K) := by rw [h.toll_eq];rfl
  have h₃ : 0 ≤ chargesC X Cs ps C₀ K V := by rw [ho]; positivity
  have stop : ∀ n, (mesh n:ℝ) ≤ w → ∀ U, Block U (mesh n) →
      Bound rk c G F U (mesh n)
        (f.expense (FH.QG.SH.MF.quad X Cb C₀ K) (trim X C₀ K) (chargesC X Cs ps C₀ K V) n U) ∨
        scale X.σ n * U.vol ≤ f.d n U := by
    intro n hw U hU
    have hi := mesh_one n
    have h0 : (mesh 0:ℝ) ≤ mesh n := by exact_mod_cast mesh_mono (Nat.zero_le _)
    rcases classify t X.σ hU with he|he|he
    · exact Or.inl ((damp_flat he).bound ((h.smaller (zero_lt_one.trans_le hi) hw).constant h0
        le_rfl hU.lg t.small G) |>.mono (f.fixed ha h₃ (t.outside U)))
    · refine Or.inl ((low_bound h t.small he hv (hi.trans hU.lg.2.2) (Nat.cast_nonneg _)
        (hw.trans_lt hr) hp).mono ?_)
      unfold Profile.expense
      exact le_trans (le_add_of_nonneg_right (mul_nonneg ha (f.enn U)))
        (le_trans (le_add_of_nonneg_right (mul_nonneg h₁ (mul_nonneg (scale_nn _ _) (volume_nn U))))
          (le_add_of_nonneg_right (mul_nonneg h₃ (f.total_nn _ U))))
    exact Or.inr he
  intro n
  induction n with
  | zero =>
    intro hw U hU
    rcases stop 0 hw U hU with he|he
    · exact he
    exact (h.minimum hc hv ((mesh_one 0).trans hU.lg.2.2)).mono
      (f.stop ha h₁ h₂ (by linarith) hs he)
  | succ n ih =>
    intro hw U hU
    rcases stop (n+1) hw U hU with he|he
    · exact he
    have hle : (mesh n:ℝ) ≤ mesh (n+1) := by exact_mod_cast mesh_mono (Nat.le_succ n)
    have lg : Large U (mesh n) :=
      ⟨hle.trans hU.lg.1,hle.trans hU.lg.2.1,hle.trans hU.lg.2.2⟩
    exact (panel_cut f h.paper (damp_add (cover_meas _)) (damp_meas (cover_meas _)) ha h₃ lg
      hle (ih (hle.trans hw))).mono (f.advance hs h₁ (by linarith) he)

#print axioms blocks
end FH.I17
