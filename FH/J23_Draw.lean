/- Shared hypotheses for estimates on the translated open ensemble. -/
import FH.J23_Index
import FH.J23_Sum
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


def Free (S : State) (Q : Box) (a : ℝ) (b : V3_D) (lam : Record)
    (k cp : ℕ) (U : ℝ) :=
  ∀ r (o : Site) (E : Patch), 1 ≤ r → r ≤ Q.s → E.Sized r →
    (∀ u : Draw Q.s k cp, ∀ t ∈ phases, E.Inside (plot Q k cp o u t) Q.s (floorSize Q.s k / 4)) →
    J12.Cost S b Q lam (fun u t ℓ =>
      er (hfun (E.flux S.P lam (plot Q k cp o u t) ℓ / r^2)))
      (er (U * (a^2 + r^(S.P.σ-1))))

structure Frame (P₀ : Params) (c : DConst) (S : State) (Q : Box) (a : ℝ)
    (b : V3_D) (lam : Record) (C : ℝ) (k cp : ℕ) (U : ℝ) : Prop
    extends Sample P₀ c S Q a b lam C where
  hk : 5 ≤ k
  room : Room Q.s k cp
  grain : (S.P.B:ℝ) ≤ Q.s/2^k
  up : 0 < U
  free : Free S Q a b lam k cp U

lemma radius_le (p : 0 ≤ d) (k j : ℕ) : radius d k j ≤ d :=
  (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
    (div_le_self p (one_le_pow₀ (by norm_num)))

lemma rel (Q : Box) (k cp : ℕ) (q : Slot) (o : Site) (u : Draw Q.s k cp) (t : ℝ) :
    let V := plot Q k cp o u t
    (rect (cell V k q) (tile q)).rel V = pin Q k q := pinned_eq ..

lemma grid_contact (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site)
    (u : Draw Q.s k cp) (t : ℝ) :
    let V := plot Q k cp o u t
    Contact (coreBox V k s.hk) (cell V k q) (tile q) :=
  core (V:=plot Q k cp o u t) h l (J21.grid s.toSample s.grain o u t) s.hk

lemma setup (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) :
    8192 ≤ radius Q.s k j ∧ (pin Q k q).Sized (radius Q.s k j) := by
  obtain ⟨u⟩ := s.room.draw
  let V := plot Q k cp 0 u 0
  have p := (grid_contact s l h 0 u 0).panel
  rw [← rel Q k cp q 0 u 0, ← show (tile q).width (cell V k q) = radius Q.s k j from width h V]
  exact ⟨p.width,J22.sized p V⟩

lemma inner (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site)
    (u : Draw Q.s k cp) (ht : θ ∈ phases) :
    (pin Q k q).Inside (plot Q k cp o u θ) Q.s (floorSize Q.s k) := by
  let V := plot Q k cp o u θ
  rw [← rel Q k cp q o u θ]
  exact J22.inside (within (grid_contact s l h o u θ)) V s.cube
    (eligible s.cube s.room s.hk o u ht).2.2.2.2.2

end FH.J23
#print axioms FH.J23.setup
#print axioms FH.J23.inner
