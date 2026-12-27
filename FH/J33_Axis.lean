/- Identify the spatial tangent and exact temporal length for any
   lateral contact slot, independently of the placement. -/
import FH.J33_Proxy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J33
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

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}


lemma axis (p : Panel B T) (v : T.f.temporal = false) (V : Box) :
    ∃ i, Across ((J22.rect B T).rel V) i (T.width B) := by
  let E := (J22.rect B T).rel V
  have d : E.dir ≠ 2 := by
    cases h : T.f <;> simp [h,Face.temporal] at v <;> simp [E,J22.Rect.rel,J22.rect,h]
  have t : E.dt = T.width B := by
    obtain ⟨x,y⟩ := J22.dt (B:=B) v
    exact (congrArg₂ (· - ·) y x).trans (J22.time p).2.2
  have sz := J22.sized p V
  by_cases h : E.dir = 0
  · exact ⟨1,d,show 1 ≠ E.dir by simp [h],by decide,sz.2.2.1 (by
      change E.dir ≠ _;simp [h]),t⟩
  exact ⟨0,d,Ne.symm h,by decide,sz.2.1 h,t⟩

lemma across (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j)
    (v : (tile q).f.temporal = false) :
    ∃ i, Across (pin Q k q) i (radius Q.s k j) := by
  obtain ⟨u⟩ := s.room.draw
  let V := plot Q k cp 0 u 0
  have p := (J23.grid_contact s l h 0 u 0).panel
  rw [← J23.rel Q k cp q 0 u 0,← show (tile q).width (cell V k q) = radius Q.s k j from width h V]
  exact axis p v V

lemma time_face (h : (tile q).f.temporal = true) :
    (pin Q k q).dir = 2 ∧ (pin Q k q).dt = 0 := by
  cases g : (tile q).f <;> simp [g,Face.temporal] at h <;>
    simp [pin,J22.pinned,J22.rect,J22.Rect.rel,g]

end FH.J33
#print axioms FH.J33.across
