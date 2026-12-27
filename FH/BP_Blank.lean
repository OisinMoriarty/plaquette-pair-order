/-
FH.BP_Blank. A single event-free vacuum gives the unmarked lower bound on the inner box.
-/
import FH.S8_Item
import FH.U_B8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Sh
def vacuum : Word := fun _ => .e

theorem evenVac (P : Params) (Q : Box) : EvenT P Q vacuum := by
  intro k₁ k₂ _ _ _ _
  simp [parity,vacuum,Letter.par]

theorem size_vol {Q : Box} {s : ℝ} (h : S8.Sized s Q) : Q.vol ≤ 8*s^3 := by
  have s0 : 0 ≤ s := by linarith [h.lo,h.hi]
  have p := mul_le_mul h.x h.y (Nat.cast_nonneg _) (by positivity)
  have e := mul_le_mul p h.hi Q.hlen.le (by positivity)
  unfold Box.vol
  linarith only [e]

theorem vol_nn (Q : Box) : 0 ≤ Q.vol := by
  have := Q.hlen
  unfold Box.vol
  positivity

theorem vacuum_occ (Q : Box) : occupation Q vacuum [] = 0 := by
  simp [occupation,wordAt,chron,run,count,vacuum,Letter.n]

theorem vacuum_lower {P : Params} {Φ : MPot} {Q : Box} {s : ℝ}
    (h0 : 0 ≤ P.ε₀) (h1 : P.ε₀ ≤ 1) (hp : U.PotOkM P.ε₀ Φ) (h : S8.Sized s Q) (g : ℝ) :
    lower (-24*s^3) (Zo P g 0 Φ .open_ Q (bare vacuum vacuum)) := by
  apply lower_of
  unfold Zo ZoF kernelF
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have e : simplex Q 0 = Set.univ := by
    ext ts
    exact iff_of_true ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ (Set.mem_univ _)
  have hφ := (abs_le.1 (phi_boundF hp h0 h.lo .open_ [] ⟨vacuum,[]⟩)).1
  have loss : -24*s^3 ≤ PhiOnM Φ Q .open_ [] ⟨vacuum,[]⟩ := by
    have e1 := mul_le_mul_of_nonneg_right h1 (vol_nn Q)
    linarith only [hφ,e1,size_vol h]
  have w : ∀ ts : Fin 0 → ℝ,
      weight P g 0 (PhiOnM Φ Q .open_ []) Q vacuum vacuum [] ts Fin.elim0 =
        er (Real.exp (PhiOnM Φ Q .open_ [] ⟨vacuum,[]⟩)) := by
    intro ts
    simp [weight,allActs,chron,run,vacuum_occ]
  simp only [e,bare,Record.timed,List.map_nil,w,mul_one,Measure.restrict_univ,lintegral_const,
    volume_pi,Measure.pi_univ,Fintype.prod_empty]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 loss)

#print axioms vacuum_lower
end FH.BP
