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

def meter (I : Finset ι) (f : ι → Box)
    (h : (I : Set ι).PairwiseDisjoint (fun i => region (f i))) (o : Fin 3) : Boxes ι where
  I := I
  R := f
  z _ := axis o
  b := 0
  sep := h
  small := by simp [n3]
  unit := fun _ _ => by simp [unit_axis]

theorem Cut.add (h : Cut I f Q) (H : Observer) (o : Fin 3) (fl : FreeList) :
    (∑ i ∈ I, H.J o (f i) fl) = H.J o Q fl := by
  let t := meter I f h.sep o
  have e : t.val = step Q (axis o) := by
    funext x s
    rw [step]
    split_ifs with hx
    · obtain ⟨i,hi,hy⟩ := h.cov _ hx
      rw [t.val_in x s (i:=i) hi hy]
      exact zero_add _
    · rw [t.val_out]
      · rfl
      · exact fun i hi hy => hx (h.sub i hi hy)
  unfold Observer.J reading
  rw [←e,current_null t rfl]
  rfl

theorem total_vol (h : (I : Set ι).PairwiseDisjoint (fun i => region (f i)))
    (u : ∀ i ∈ I, region (f i) ⊆ region Q) : (∑ i ∈ I, (f i).vol) ≤ Q.vol :=
by
  have v := measure_mono (μ:=volume) (show (⋃ i ∈ I, region (f i)) ⊆ region Q from
    Set.iUnion₂_subset u)
  rw [measure_biUnion_finset h (fun _ _ => region_meas _),region_vol] at v
  simp only [region_vol] at v
  have w := ENNReal.toReal_mono ENNReal.ofReal_ne_top v
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at w
  simpa only [ENNReal.toReal_ofReal (F8.volume_nn _)] using w

#print axioms Cut.add
end FH.G22
