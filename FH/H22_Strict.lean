import FH.H22_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

theorem strict_window {ψ : Vec → ℝ} (s : FHE.Strict σ ℓ ψ) :
    ∃ L > 0, ∃ ε > 0, er (L+ε) < ℓ ∧ ∀ x ∈ zone, -2*L ≤ σ*ψ x ∧ σ*ψ x ≤ 0 := by
  obtain ⟨g,d,p,r⟩ := s
  rw [FHE.clQ] at r
  have z : (0:Vec) ∈ zone := ⟨le_rfl,fun _ => zero_le_one⟩
  by_cases e : ℓ = ⊤
  · obtain ⟨M,h⟩ := zone_compact.exists_bound_of_continuousOn
      ((continuous_const (y:=σ)).mul g.continuous).continuousOn
    have m := (norm_nonneg _).trans (h _ z)
    refine ⟨M+1,by linarith,1,one_pos,by rw [e];exact ENNReal.ofReal_lt_top,?_⟩
    intro x hx
    have u := h x hx
    rw [Real.norm_eq_abs] at u
    exact ⟨by linarith [(abs_le.mp u).1],by linarith [(r x hx).1]⟩
  have t : d ≤ ℓ.toReal := by linarith [(r _ z).1,(r _ z).2 e]
  refine ⟨ℓ.toReal-d/4,by linarith,d/8,by positivity,?_,?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff (p.trans_le t)).mpr (by linarith) |>.trans_eq (ENNReal.ofReal_toReal e)
  · intro x hx
    exact ⟨by linarith [(r x hx).2 e],by linarith [(r x hx).1]⟩

#print axioms strict_window
end FH.H22
