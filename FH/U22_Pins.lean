import FH.U22_Raise
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}

def pinConst (α B q₀ CA : ℝ) := pinPrice α B*CA / q₀

theorem branch (h : V22.Run rule Y₀ Df0 kmax cq Cq cs ws es q₁ q₀ ℓ md gg)
    (m : ℕ) :
    (cs m).H = ⊤ ∨ FH.QG.SH.Gauge.eta (cs m) md q₀ = q₀*(cs m).a*(cs m).D := by
  have t := h.normal.gauge
  have p := (h.fails m).adm.1
  cases md with
  | free => exact False.elim (by have u := (t m).1; simp [p] at u)
  | zero => exact False.elim (h.nonzero t.1)
  | pos => exact Or.inr (by simp [FH.QG.SH.Gauge.eta])
  | top => exact Or.inl (t m).2.1

theorem prepared_pins (h : Prepared Y₀ c w β γ α B C M ε)
    (p : 0 < q₀) (a : 0 < CA) (z : w.A c γ ≤ CA*c.T)
    (s : c.H = ⊤ ∨ β = q₀*c.a*c.D) :
    Paid h.law.sample.mean (fun fl => (((watch c w).hist fl).M:ℝ))
      (pinConst α B q₀ CA * (c.a*c.D^2)) := by
  have k := zero_lt_one.trans_le (pinPrice_one h.law.quad h.law.skin)
  have d := h.dpos
  have x := h.law.low
  rcases s with s|s
  · refine ((Paid.const h.law.sample.mean (le_refl 0)).cost (by unfold pinConst;positivity)).shrink ?_
    intro fl hl
    change ((w.h fl).M:ℝ) ≤ 0
    simp [h.law.no_pins h.law.window s hl]
  have y : 0 < β := s.symm ▸ (show 0 < q₀*c.a*c.D by positivity)
  refine (h.law.pins_paid y).cost ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z k.le)
    (inv_pos.mpr y).le).trans_eq ?_
  rw [s,show c.T = c.a^2*c.D^3 from rfl,pinConst]
  field_simp

#print axioms prepared_pins
end FH.U22
