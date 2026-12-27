/-
  Constant tilts specialize to exactly the published marked graph kernel, with its prescribed slope and full edge charges.
-/
import FH.SH_MExchange
import FH.K_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR

def displacement (G : Graph) (b : Fin 3 → ℝ) (e : Fin G.E) : ℝ :=
  let E := G.edge e
  let a := G.node E.tl
  let d := G.node E.hd
  (E.ne : ℝ) * (((d.site.1 - a.site.1 : ℤ) : ℝ) * b 0 +
    ((d.site.2 - a.site.2 : ℤ) : ℝ) * b 1 + (d.time - a.time) * b 2)

def fixed (P : Params) (G : Graph) (b : Fin 3 → ℝ) : Tilt G :=
  ⟨fun y => mvE b y.2,displacement G b,
    fun Q w l => b 2 * (occupation Q w l - P.ν * Q.vol)⟩

theorem fixed_change (P : Params) (G : Graph) (b : Fin 3 → ℝ) (Q : Box) (lam : Record)
    (ℓ : List Ev) : change P (fixed P G b) b Q lam ℓ = 0 := by
  have he : aggregate Q G (fixed P G b).edge = edgeX Q 1 G (fun _ => b) := rfl
  have hm : (ℓ.map fun y => (fixed P G b).mv y - mvE b y.2).sum = 0 := by
    induction ℓ with
    | nil => rfl
    | cons y ℓ ih => rw [List.map_cons,List.sum_cons,ih];simp [fixed]
  rw [change,he,sub_self,zero_add]
  unfold work
  dsimp only
  rw [hm,zero_add]
  exact sub_self _

theorem fixed_mass (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) {lam : Record}
    (hp : plain lam) (G : Graph) (Fl : List Flag) (b : Fin 3 → ℝ) :
    mass Q (cash rk c E Q lam G Fl (fixed c.P G b)) =
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) := by
  rw [mass_change rk c E Q hp G Fl (fixed c.P G b) b]
  simp only [fixed_change,Real.exp_zero,ENNReal.ofReal_one]

theorem fixed_add (P : Params) (G : Graph) (b : Fin 3 → ℝ) : AddVert (fixed P G b) := by
  intro ι I B Q S lam ℓ L u v D p
  simp only [fixed]
  rw [p.occupation D,← D.vol,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]

theorem events_eq (Q : Box) (lam : Record) (G : Graph)
    {n : ℕ} (ts : Fin n → ℝ) (e : Fin n → FreeEvent) :
    events lam Q G (lst ts e) = allActs (lam.timed ++ nodes Q G) ts e := by
  unfold events allActs
  rw [List.map_ofFn]
  rfl

open FH.K in
theorem occ_borel (Q : Box) (lam : Record) (G : Graph) (n : ℕ) (e : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => occupation Q lam.wlo (events lam Q G (lst ts e)) := by
  simp only [events_eq,allActs_eq]
  exact (sort_dm (T := fun ts : Fin n → ℝ => ts) measurable_id (symA (lam.timed ++ nodes Q G) e)).meas
    (G := fun l ts => occupation Q lam.wlo (l.map (FH.K.evT ts))) fun l => occ_meas Q lam.wlo l

theorem fixed_meas (P : Params) (G : Graph) (b : Fin 3 → ℝ) : IsMeas (fixed P G b) where
  mv := fun e => by simp only [fixed]; exact measurable_const
  vert := fun Q lam n e => by
    simp only [fixed]
    exact measurable_const.mul ((occ_borel Q lam G n e).sub_const _)

#print axioms fixed_mass
#print axioms fixed_add
#print axioms fixed_meas
end FH.QG.SH.MF
