import FH.G22_Cover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.M22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

def Span (d x : ℝ) (i : ℕ) :=
  (i:ℝ)*d-d/8 ≤ x ∧ x ≤ i*d+9*d/8

theorem near_axis {b : ℤ} {r : ℕ}
    (h : V22.room d n) (f : |(r:ℝ) - (n+1:ℝ)*d| ≤ 128) (a : k ≤ n)
    (x : ℝ) (u : (zleft b (Lof d) k : ℝ) - 1/2 ≤ x)
    (v : x < (zleft b (Lof d) k : ℝ) + zwidth r (Lof d) n k - 1/2) :
    Span d (x-((b:ℝ)-1/2)) k := by
  have p := h.pos
  have y := residual_le h f
  obtain ⟨l,g⟩ := abs_le.mp (FH.Lof_near p.le)
  have t : (k:ℝ) ≤ n := Nat.cast_le.mpr a
  have t₀ : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have n₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold V22.room at h
  unfold zleft at u v
  push_cast at u v
  constructor
  · linarith [mul_le_mul_of_nonneg_left l t₀]
  · rw [zwidth] at v
    split_ifs at v with e
    · subst k
      rw [Nat.cast_sub y,Nat.cast_mul] at v
      linarith [(abs_le.mp f).2]
    · linarith [mul_le_mul_of_nonneg_left g t₀]

theorem near_time (h : 0 < d) (k : ℕ) (x t : ℝ)
    (u : F8.left t d k ≤ x) (v : x < F8.left t d k + d) :
    Span d (x-t) k := by
  unfold F8.left at u v
  constructor <;> linarith

#print axioms near_axis
end FH.G22
