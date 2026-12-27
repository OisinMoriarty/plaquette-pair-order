/-
Shortness follows from GraphW itself. The current endpoints in particular
may differ in time from the immutable endpoints on a recut graph.
-/
import FH.Trials_Rims
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

theorem incident {p q : Site × ℝ} (h : FHG.EdgeKind p q) :
    |(p.1.1:ℝ)-q.1.1| ≤ 1 ∧ |(p.1.2:ℝ)-q.1.2| ≤ 1 ∧ |p.2-q.2| ≤ 1 := by
  have spoke {x y : ℝ} (he : x = ⌊y⌋ ∨ x = ⌈y⌉) : |x-y| ≤ 1 := by
    rcases he with rfl|rfl
    · rw [abs_le];constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y]
    · rw [abs_le];constructor <;> linarith [Int.le_ceil y,Int.ceil_lt_add_one y]
  rcases h with ⟨ha,he,_⟩|⟨ha,u,⟨ht,hu⟩|⟨ht,hu⟩⟩|⟨ha,he|he⟩
  · unfold adjacent at ha
    have hx : |p.1.1-q.1.1| ≤ 1 := by rw [abs_le];omega
    have hy : |p.1.2-q.1.2| ≤ 1 := by rw [abs_le];omega
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy,by simp [he]⟩
  · rw [ha,ht,hu];norm_num
  · rw [ha,ht,hu];norm_num
  · exact ⟨by simp [ha],by simp [ha],spoke he⟩
  · exact ⟨by simp [ha],by simp [ha],by rw [abs_sub_comm];exact spoke he⟩

theorem short (h : FHGR.U.GraphW Q Γ) (i : Fin Γ.E) :
    FHG.pt (Γ.node (Γ.edge i).tl) ∈ FHG.Q3 (FHG.pt (Γ.node (Γ.edge i).hd)) 4 := by
  obtain ⟨hx,hy,ht⟩ := incident (h.kind i)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.ends i
  simp only [FHG.pt,FHG.Q3,Set.mem_setOf_eq,h₁,h₂]
  unfold η at h₃ h₄
  exact ⟨by linarith,by linarith,abs_le.mpr (by
    constructor <;> linarith [abs_le.mp h₃,abs_le.mp h₄,abs_le.mp ht])⟩

theorem swap4 {p q : V3} (h : p ∈ FHG.Q3 q 4) : q ∈ FHG.Q3 p 4 := by
  obtain ⟨hx,hy,ht⟩ := h
  exact ⟨by rw [abs_sub_comm];exact hx,by rw [abs_sub_comm];exact hy,by rw [abs_sub_comm];exact ht⟩
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.short

