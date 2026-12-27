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

def Hit (Q R : Box) := (region Q ∩ region R).Nonempty

theorem Hit.time (h : Hit Q R) :
    max Q.t0 R.t0 < min Q.t1 R.t1 := by
  obtain ⟨x,z,u⟩ := h
  exact lt_of_le_of_lt (max_le z.2.2.1 u.2.2.1) (lt_min z.2.2.2 u.2.2.2)

def clip (Q R : Box) : Box :=
  if h : Hit Q R then
    ⟨max Q.x1 R.x1,max Q.x2 R.x2,
      (min (Q.x1+Q.L1) (R.x1+R.L1) - max Q.x1 R.x1).toNat,
      (min (Q.x2+Q.L2) (R.x2+R.L2) - max Q.x2 R.x2).toNat,
      max Q.t0 R.t0,min Q.t1 R.t1 - max Q.t0 R.t0,1,Q.ph,sub_pos.mpr h.time⟩
  else Q

theorem Hit.region (h : Hit Q R) : region (clip Q R) = region Q ∩ region R := by
  have z (s : Site) : s ∈ (clip Q R).sites ↔ s ∈ Q.sites ∧ s ∈ R.sites := by
    simp only [clip,dif_pos h,Box.sites,Finset.mem_product,Finset.mem_Ico]
    omega
  apply Set.ext
  intro x
  rw [Set.mem_inter_iff,region_iff,region_iff,region_iff,z]
  simp only [clip,dif_pos h,Box.t1,add_sub_cancel,max_le_iff,lt_min_iff]
  tauto

theorem Hit.small (h : Hit Q R) (p : M22.Small Q d) : M22.Small (clip Q R) d := by
  simp only [M22.Small,clip,dif_pos h]
  refine ⟨le_trans (Nat.cast_le.mpr ?_) p.1, le_trans (Nat.cast_le.mpr ?_) p.2.1,?_⟩
  · dsimp; omega
  · dsimp; omega
  · have a := min_le_left Q.t1 R.t1
    unfold Box.t1 at a ⊢
    linarith only [a,le_max_left Q.t0 R.t0,p.2.2]

#print axioms Hit.region
end FH.G22
