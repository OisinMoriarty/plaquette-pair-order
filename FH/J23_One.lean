/- Uncentered face energy at one fixed tile. -/
import FH.J23_Draw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


def readAt (Q : Box) (k : ℕ) (hk : 5 ≤ k) (cp : ℕ) (lam : Record)
    (o : Site) (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  J10.read (coreBox (plot Q k cp o u t) k hk) lam ℓ

def line (P : Params) (Q : Box) (k : ℕ) (hk : 5 ≤ k) (cp : ℕ)
    (lam : Record) (o : Site) (q : Slot) (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  flux P (cell (plot Q k cp o u t) k q) (readAt Q k hk cp lam o u t ℓ) (tile q)

lemma sub_margin {E : Patch} (h : E.Inside V d r) (p : 0 ≤ r) :
    E.Inside V d (r/4) := by
  obtain ⟨l,x,w,y,v,t⟩ := h;repeat' apply And.intro
  all_goals linarith

lemma patch_cost (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site) :
    let r := radius Q.s k j
    J12.Cost S b Q lam (fun u t ℓ =>
      er (hfun ((pin Q k q).flux S.P lam (plot Q k cp o u t) ℓ/r^2)))
      (er (U * (a^2 + r^(S.P.σ-1)))) :=
  s.free _ o _ ((by norm_num : (1:ℝ) ≤ 8192).trans (setup s l h).1)
    (radius_le s.room.1.le _ _) (setup s l h).2 fun u _ m =>
      sub_margin (inner s l h o u m) ((by norm_num : (0:ℝ) ≤ 2).trans s.room.width)

lemma open_cost (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site) :
    let r := radius Q.s k j
    J12.Cost S b Q lam (fun u t ℓ =>
      er (hfun (line S.P Q k s.hk cp lam o q u t ℓ/r^2)))
      (er (U * (a^2 + r^(S.P.σ-1)))) := by
  intro r
  refine (patch_cost s l h o).mono (fun u t _ => ?_) le_rfl
  let V := plot Q k cp o u t
  refine J22.mono_ae (coreBox V k s.hk) s.cube fun ℓ _ ok _ nt => ?_
  unfold line readAt
  rw [J22.raw (grid_contact s l h o u t) nt ok V,← rel Q k cp q o u t]

lemma center (T : Tile) (x a : ℝ) (v : V3_D) :
    hfun (x - a*T.f.dot v) ≤ 2*(a^2*n3 v^2) + 2*hfun x := by
  have w : (T.f.dot v)^2 ≤ n3 v^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (FH.abs_dot_le ..) 2
  rw [sub_eq_add_neg]
  refine (hfun_add ..).trans ?_
  have b := hfun_le_sq (-(a*T.f.dot v))
  rw [neg_sq,mul_pow] at b
  linarith only [b,mul_le_mul_of_nonneg_left w (sq_nonneg a)]

end FH.J23
#print axioms FH.J23.open_cost
#print axioms FH.J23.center
