/- An individual patch under the actual open law. Concentration is
   needed only in the three coordinate directions. -/
import FH.J27_Error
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


def Tests (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (a : ℝ) (v : V3_D) (D ε : ℝ) : Prop :=
  ∀ i B, FHGR.InB Q B D →
    hist S b Q lam (J11.err S.P B lam a v (unit i)) ≤
      er (ε*a*Q.vol) * Zfree S b .open_ Q lam

def charge (U a d σ : ℝ) (v : V3_D) (n : ℕ) (ε : ℝ) :=
  roundPrice a d v n + ((n:ℝ)⁻¹*(ε*a*d^3) + J26.cost U a d σ n)

lemma patch_bound (s : J23.Frame P₀ c S Q a b lam C k cp U)
    (e : Setup Q k cp o E r n) (h : Rounded E r) (he : 0 ≤ ε)
    (dp : 0 < D) (hm : D ≤ floorSize Q.s k/4) (hl : D ≤ (n:ℝ)/2)
    (f : Tests S b Q lam a v D ε) :
    J12.Cost S b Q lam (fun u t ℓ =>
      er |face S.P (plot Q k cp o u t) lam ℓ E - a*r^2*v E.dir|)
      (er (charge U a Q.s S.P.σ v n ε)) := by
  let vol := fun (u : Draw Q.s k cp) (t : ℝ) =>
    J11.err S.P (e.test (plot Q k cp o u t)) lam a v (unit E.dir)
  have x : J12.Cost S b Q lam vol (er (ε*a*Q.vol)) :=
    J12.of_bound fun u _ ht => f _ _ (e.inB s.cube dp hm hl u ht)
  obtain ⟨Φ,hs⟩ := s.rep
  have c₁ := x.mul (er (n:ℝ)⁻¹) ENNReal.ofReal_ne_top
  have c₂ := J12.Cost.add c₁ (e.near s) hs (fun u t _ i ev =>
    measurable_const.mul (err_meas _ _ _ _ _ _ i ev))
  let y := roundPrice a Q.s v n
  have c₃ : J12.Cost S b Q lam (fun (_ : Draw Q.s k cp) _ _ => er y) (er y) :=
    J12.of_bound fun _ _ _ => (J11.hist_const _).le
  have np : (0:ℝ) < n := by exact_mod_cast e.npos
  refine (c₃.add c₂ hs (fun _ _ _ _ _ => measurable_const)).mono ?_ ?_
  · intro i t _
    refine J11.hist_mono fun ℓ => ?_
    dsimp only [vol,J11.err]
    rw [dot_unit]
    exact decompose np (rounding e h (plot Q k cp o i t) s.ap.le v)
  · have ap := s.ap
    have dp := zero_lt_one.trans_le s.size
    have up := s.up
    have fn := fee_nonneg (σ:=S.P.σ) s.up s.ap dp (by linarith : 0 < (n:ℝ)+1)
    have p : 0 ≤ y := by unfold y roundPrice n3; positivity
    have q : 0 ≤ J26.cost U a Q.s S.P.σ n := by unfold J26.cost; positivity
    rw [s.vol,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) q,← ENNReal.ofReal_add p (by positivity)]
    exact le_rfl

end FH.J27
#print axioms FH.J27.patch_bound
