/- All contact tiles in a given level use the same slab width; no
   constants depend on the spatial base or on the chosen tile. -/
import FH.J27_Line
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J27
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)


lemma slot_bound (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site)
    (np : 0 < n) (hs : 16 < floorSize Q.s k / 4)
    (hf : (n:ℝ)+1 ≤ floorSize Q.s k / 2)
    (hr : (n:ℝ)+1 ≤ radius Q.s k j)
    (he : 0 ≤ ε) (dp : 0 < D) (hm : D ≤ floorSize Q.s k/4) (hl : D ≤ (n:ℝ)/2)
    (f : Tests S b Q lam a v D ε) :
    J12.Cost S b Q lam (gapLine S.P Q k s.hk cp lam o a v j q)
      (er (charge U a Q.s S.P.σ v n ε)) := by
  have e : Setup Q k cp o (pin Q k q) (radius Q.s k j) n :=
    ⟨np,hs,hf,hr,J23.radius_le s.room.1.le _ _,
      flat_rect _ _ _,(J23.setup s l h).2,fun i _ ht => J23.inner s l h o i ht⟩
  have p : Rounded (pin Q k q) (radius Q.s k j) := by
    obtain ⟨u⟩ := s.room.draw
    let V := plot Q k cp o u 0
    rw [← J23.rel Q k cp q o u 0,← show (tile q).width (cell V k q) = radius Q.s k j from width h V]
    exact rounded (J23.grid_contact s l h o u 0).panel V
  refine (patch_bound s e p he dp hm hl f).mono (fun u t _ => ?_) le_rfl
  let V := plot Q k cp o u t
  refine J22.mono_ae (coreBox V k s.hk) s.cube fun ℓ _ ok _ nt => ?_
  unfold gapLine
  rw [register s l h o u t nt ok]

end FH.J27
#print axioms FH.J27.slot_bound
