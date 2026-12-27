import FH.G22_Zone
import FH.HX_WA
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

def key (j : ℕ) (a : FHE.Cx j) : Ix := (a 0,a 1,a 2)

theorem key_mem (a : FHE.Cx j) : key j a ∈ boardN j := by
  simp only [boardN,cells,V22.count,Finset.mem_product,Finset.mem_range,key]
  exact ⟨(a 0).2,(a 1).2,(a 2).2⟩

theorem key_index (a : FHE.Cx j) (o : Fin 3) : index (key j a) o = a o := by
  fin_cases o <;> rfl

theorem key_sum (j : ℕ) (r : Ix → ℝ) :
    (∑ i ∈ boardN j, r i) = ∑ a : FHE.Cx j, r (key j a) := by
  symm
  refine Finset.sum_bij (fun a _ => key j a) (fun a _ => key_mem a) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ e
    change key j a = key j b at e
    funext o
    exact Fin.ext (by rw [←key_index,←key_index,e])
  · intro i hi
    have h (o : Fin 3) : index i o < 2^j := by
      rw [←V22.count];exact Nat.lt_succ_of_le (idx hi o)
    exact ⟨fun o => ⟨_,h o⟩,Finset.mem_univ _,rfl⟩

theorem key_near {a : FHE.Cx j} {v : Vec} (h : v ∈ FHE.cell j a) :
    dist (corner j (key j a)) v ≤ (2^j:ℝ)⁻¹ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2^j:ℝ)⁻¹)).mpr
  intro o
  rw [Real.norm_eq_abs,Pi.sub_apply,corner,key_index,abs_le]
  have w := (h o).2
  rw [add_div,one_div] at w
  constructor <;> linarith [(h o).1,w,show 0 < (2^j:ℝ)⁻¹ by positivity]

#print axioms key_sum
end FH.G22
