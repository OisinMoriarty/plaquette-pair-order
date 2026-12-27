import FH.G22_Zone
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

theorem Kin.dist (h : Kin i p) (j : ℕ) :
    dist (corner j i) (corner (j+1) p) ≤ 2/(2^j:ℝ) := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro o
  have a : 2*(index i o:ℝ) ≤ index p o + 3 := by exact_mod_cast (h o).1
  have b : (index p o:ℝ) ≤ 2*index i o + 3 := by exact_mod_cast (h o).2
  rw [Real.norm_eq_abs,Pi.sub_apply,corner,corner,pow_succ,abs_le]
  constructor <;> field_simp <;> linarith

theorem form_pair (h : panel Q j) (u : panel Q (j+1)) (H : Observer) (fl : FreeList)
    (b : Vec → Vec) :
    form H fl (boardN j) (blocks Q j) (b ∘ corner j) -
        form H fl (boardN (j+1)) (blocks Q (j+1)) (b ∘ corner (j+1)) =
      form H fl (layer Q j) (grains Q j) (fun z =>
        b (corner j z.1) - b (corner (j+1) z.2)) := by
  have s : Cut (layer Q j) (grains Q j) Q := overlay h.cut u.cut
  rw [form_finer (p:=Prod.fst) h.cut s (fun _ a => (pairs_mem.mp a).1.1)
      (fun w a => by rw [grains,pairs_region a];exact Set.inter_subset_left),
    form_finer (p:=Prod.snd) u.cut s (fun _ a => (pairs_mem.mp a).1.2)
      (fun w a => by rw [grains,pairs_region a];exact Set.inter_subset_right),←form_sub]
  rfl

#print axioms form_pair
end FH.G22
