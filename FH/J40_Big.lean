import FH.J39_Scale
import FH.J39_Pack
import FH.J39_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J40
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J14 (Sample)
open FH.J23 (Frame)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}
open FHG (RankRule)
variable {rk : RankRule} {X₀ : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

open FH.QG.SH.Avg (Patch)
open FH.HX.Sh (ind_t ind_f ind_meas)

variable {E : Patch} {Φ : MPot} {ι : Type} [Fintype ι]
variable {M H X σ τ cμ cP Cb Ca : ℝ}

open FH.DT.Free (ratio ratio_pos drift Certificate density)
open FH.J39 (total)


lemma big (s : Sample P₀ c S Q a b lam M) (rm : Room Q.s k cp)
    (cert : Certificate S Q b lam m a D τ σ cμ cP C Cb Cp M)
    (org : DT.Free.Origin m Q) (eq : Q.s = m) (hr : 1 ≤ r) (le : r ≤ Q.s)
    (dir : E.dir = 2) (dt : E.dt = 0) (size : E.Sized r)
    (inner : ∀ i : Draw Q.s k cp, ∀ t ∈ phases, E.Inside (plot Q k cp o i t) Q.s (floorSize Q.s k))
    (x : 256*ratio k ≤ r) :
    J12.Cost S b Q lam (fun i t ℓ => J23.frozen E (plot Q k cp o i t) lam ℓ)
      (er (total (density τ C Cp Cb σ M) k cp * (a^2+r^(S.P.σ-1)))) := by
  have xp : 0 < density τ C Cp Cb σ M :=
    DT.Free.density_pos (DT.Free.certificate_gross cert) cert.hp cert.hm
  obtain ⟨j,hi,h,u⟩ := DT.Free.step_exists x
  have hd : 2^j ≤ m := by
    have t := DT.Free.step_four h
    exact_mod_cast (show (2:ℝ)^j ≤ m by linarith [show (0:ℝ) < 2^j by positivity])
  have hm : 2 ≤ m := (show 2 ≤ (2:ℕ)^j by
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by decide : 0<2) hi)).trans hd
  refine J39.avg s (J39.joint o E lam) ?_
  intro t ht
  have pk := J39.pack org eq cert.wall dir dt size le h hi rm.2.1 (fun i => inner i t ht)
  have count := DT.Free.count_bound cert hm hd hi (J39.spaced E t) pk
    (J39.seen Q k cp o E lam t)
  simp only [J39.sum]
  rw [J39.expected]
  refine count.trans (mul_le_mul_right' ?_ _)
  rw [s.vol,cert.eq,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (J39.scale a hr cert.pos.le h u xp.le rm)

end FH.J40
#print axioms FH.J40.big
