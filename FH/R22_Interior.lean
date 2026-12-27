import FH.R22_Sites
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
variable {p : V3}

theorem vol_inner (Q : Box) (R : Box) :
    volume (inner Q R) = er (R.vol / Q.vol) := by
  have e (o : Fin 3) : top Q R o - bottom Q R o = ext R o / ext Q o := by
    rw [top,bottom,loc,loc,←sub_div,sub_sub_sub_cancel_right,side_diff]
  have d (o) : 0 ≤ ext R o / ext Q o := div_nonneg (ext_nn _ _) (ext_nn _ _)
  rw [inner,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ioo,e]
  rw [Fin.prod_univ_three,←ENNReal.ofReal_mul (d 0),
    ←ENNReal.ofReal_mul (mul_nonneg (d 0) (d 1))]
  simp only [Box.vol,ext]
  congr 1
  rw [div_mul_div_comm,div_mul_div_comm];rfl

theorem measure_inner (Q R : Box) : MeasurableSet (inner Q R) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

theorem in_sides (p : V3) (R : Box) :
    p ∈ region R ↔ ∀ o : Fin 3,
      low R o ≤ ![p.1,p.2.1,p.2.2] o ∧ ![p.1,p.2.1,p.2.2] o < high R o := by
  constructor
  · intro e o
    fin_cases o
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  · intro e;exact ⟨e 0,e 1,e 2⟩

theorem on_grid (h : H22.Thick Q) :
    p ∈ region R ↔ ∀ o, bottom Q R o ≤ loc3 Q p o ∧ loc3 Q p o < top Q R o := by
  rw [in_sides]
  exact forall_congr' fun o => by
    simp only [bottom,top,loc3,loc,div_le_div_iff_of_pos_right (ext_pos h o),
      div_lt_div_iff_of_pos_right (ext_pos h o),sub_le_sub_iff_right,sub_lt_sub_iff_right]

#print axioms vol_inner
#print axioms on_grid
end FH.R22
