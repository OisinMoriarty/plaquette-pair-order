import FH.R22_Supported
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
theorem form_single (H : Observer) (Q : Box) (fl : FreeList) (δ : ℝ)
    (a b : Vec) (o : Fin 3) (j : ℕ) :
    form H fl (boardN j) (blocks Q j) (probe δ a b o ∘ corner j) =
      ∑ i ∈ boardN j, bump δ a b (corner j i) * H.J o (blocks Q j i) fl := by
  simp [form,probe,axis]

theorem Guard.read (v : Guard Q R δ a b) (h : panel Q j) (q : H22.Thick Q)
    (k : 3/2^j ≤ δ) (H : Observer) (o) (fl) :
    form H fl (boardN j) (blocks Q j) (probe δ a b o ∘ corner j) =
      ∑ i ∈ struck Q R j, bump δ a b (corner j i) * H.J o (part Q R j i) fl := by
  rw [form_single,struck,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i m
  by_cases l : bump δ a b (corner j i) = 0
  · simp [l]
  split_ifs with z
  · rw [v.step h q k (hit_iff.mpr ⟨m,z⟩) l]
  · have e : ∀ s t, point s t ∉ region (blocks Q j i) :=
      fun s t u => z ⟨point s t,u,v.member h q k m l u⟩
    have a1 : FH.QG.SH.MF.step (blocks Q j i) (axis o) = 0 := by
      funext s t o
      simp [FH.QG.SH.MF.step,e]
    rw [Observer.J,reading,a1]
    have t := reading_smul H.P (H.hist fl) (blocks Q j i) (axis o) 0
    have eq : FH.QG.SH.MF.step (blocks Q j i) 0 = 0 := by
      funext s t o
      simp [FH.QG.SH.MF.step]
    rw [zero_smul,reading,eq,zero_mul] at t
    rw [t,mul_zero]

#print axioms Guard.read
end FH.R22
