/- The registered discrepancy uses the actual outward normal, with
   the same sign applied to the observed and target fluxes. -/
import FH.J27_Patch
import FH.J23_Surface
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

lemma register (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site)
    (u : Draw Q.s k cp) (t : ℝ)
    (nt : J22.Starts (coreBox (plot Q k cp o u t) k s.hk) ℓ) (ok : Moves Q ℓ)
    (v : V3_D) (r : ℝ) :
    |line S.P Q k s.hk cp lam o q u t ℓ - a*r^2*(tile q).f.dot v| =
    |face S.P (plot Q k cp o u t) lam ℓ (pin Q k q) - a*r^2*v (pin Q k q).dir| := by
  let V := plot Q k cp o u t
  unfold J23.line J23.readAt
  rw [J22.register (J23.grid_contact s l h o u t) nt ok V S.P lam,
    ← J23.rel Q k cp q o u t, J22.dot _ (cell V k q), mul_left_comm (a*r^2),← mul_sub]
  rw [abs_mul]
  have eq : |J22.sgn (tile q).f| = 1 := by
    cases (tile q).f <;> simp [J22.sgn]
  rw [eq,one_mul]
  rfl

def gapLine (P : Params) (Q : Box) (k : ℕ) (hk : 5 ≤ k) (cp : ℕ) (lam : Record)
    (o : Site) (a : ℝ) (v : V3_D) (j : ℕ) (q : J23.Slot)
    (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  er |line P Q k hk cp lam o q u t ℓ - a*(radius Q.s k j)^2*(tile q).f.dot v|

lemma gap_meas (P : Params) (Q : Box) (k : ℕ) (hk : 5 ≤ k) (cp : ℕ) (lam : Record)
    (o : Site) (a : ℝ) (v : V3_D) (j : ℕ) (q : J23.Slot)
    (u : Draw Q.s k cp) (t : ℝ) :
    Meas (gapLine P Q k hk cp lam o a v j q u t) :=
  let V := plot Q k cp o u t
  J22.price_meas P (coreBox V k hk) (cell V k q) (tile q) lam
    (fun x => er |x-a*(radius Q.s k j)^2*(tile q).f.dot v|)

end FH.J27
#print axioms FH.J27.register
#print axioms FH.J27.gap_meas
