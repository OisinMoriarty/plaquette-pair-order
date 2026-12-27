import FH.G22_Tag
import FH.G22_Refine
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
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

theorem Hit.right (h : Hit Q R) (p : M22.Small R d) : M22.Small (clip Q R) d := by
  simp only [M22.Small,clip,dif_pos h]
  refine ⟨le_trans (Nat.cast_le.mpr ?_) p.1, le_trans (Nat.cast_le.mpr ?_) p.2.1,?_⟩
  · dsimp; omega
  · dsimp; omega
  · have a := min_le_right Q.t1 R.t1
    unfold Box.t1 at a ⊢
    linarith only [a,le_max_right Q.t0 R.t0,p.2.2]

theorem panel.width (h : panel Q j) (i : Ix) :
    let R := blocks Q j i
    let y := 2*(Q.s / 2^j)
    (R.L1:ℝ) ≤ y ∧ (R.L2:ℝ) ≤ y ∧ R.len ≤ y := by
  have a := (Fits.block h i).up
  have b : 2*(3*(Q.s/2^j)/4) ≤ 2*(Q.s/2^j) := by linarith [(Fits.size h).pos]
  exact ⟨a.1.le.trans b,a.2.1.le.trans b,a.2.2.le.trans b⟩

theorem panel.small (h : panel Q j) (he : 2*(Q.s / 2^j) ≤ 8*d) (i : Ix) :
    M22.Small (blocks Q j i) d :=
  ⟨(h.width i).1.trans he,(h.width i).2.1.trans he,(h.width i).2.2.trans he⟩

theorem panel.volume (h : panel Q j) : 0 < Q.s ∧ Q.vol ≤ 64 * Q.s^3 := by
  have d : 1024 ≤ Q.s := (Fits.size h).big.trans (div_le_self
    (Q.hlen.le.trans_eq (Fits.cube h).2.2.2) (one_le_pow₀ (by norm_num)))
  have a : 0 < Q.s := by linarith
  refine ⟨a,(V22.box_volume (Fits.cube h) rfl (by linarith)).trans ?_⟩
  gcongr
  norm_num

#print axioms panel.width
#print axioms panel.volume
end FH.G22
