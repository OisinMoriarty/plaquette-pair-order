/- Average all admissible phases without assuming measurability of rank-dependent samples. -/
import FH.P12_Series
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}
variable {c : Case} {w : Wit} {R : Patch} {Y₀ : Fixd} {rk₀ : FH.B.RankRule}
variable {J K ε σ ξ : ℝ}
open Gauge
variable {ph : Phase} {X₀ v₀ : V3} {d₀ u₀ κ κ₀ ξ₀ : ℝ} {ρ : RCand} {j : ℕ}
open Classical
variable {ι : Type} {f₀ g₀ : V3 → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
variable {F₀ G₀ : FreeList → V3 → ℝ≥0∞}

theorem phase_bound (h : Sample rk c w) (ha : ∑' ph, ρ.law ph = 1)
    (F : MHist → Box → ℝ≥0∞)
    (hc : ∀ ph, ρ.law ph ≠ 0 → Charged h.mean ρ.κ ρ.u
      (fun fl v => F (w.h fl) (cand ph ρ.x ρ.u v)) C) :
    w.EE rk c ρ F ≤ er C := by
  have cnt : Function.Injective fun p : Phase => (p.o,p.up1,p.up2,p.rev) :=
    fun p q e => by cases p; cases q;simp_all
  letI : Countable Phase := cnt.countable
  have sel (ph : Phase) : ∃ g, FM g ∧ h.mean.E g ≤ er C ∧
      ∀ fl, h.mean.live fl → ρ.law ph ≠ 0 →
        placeE ρ.κ ρ.u (fun v => F (w.h fl) (cand ph ρ.x ρ.u v)) ≤ g fl := by
    by_cases hn : ρ.law ph = 0
    · refine ⟨fun _ => er 0,fun _ _ => measurable_const,?_,fun _ _ he => (he hn).elim⟩
      rw [h.mean.const];simp
    obtain ⟨_,g,m,hg,hf⟩ := hc ph hn
    exact ⟨g,m,hg,fun fl hl _ => (hf fl hl).le⟩
  choose g hg hm hp using sel
  rw [Wit.EE,←Sample.eq h]
  refine le_trans ?_ (series_bound h hg ha hm)
  apply h.mean.mono
  intro fl hl
  rw [RCand.avg]
  apply ENNReal.tsum_le_tsum
  intro ph
  by_cases he : ρ.law ph = 0
  · simp [he]
  · exact mul_le_mul_left' (hp ph fl hl he) _

#print axioms phase_bound
end FH.QG.SH.MF.Tr.R12
