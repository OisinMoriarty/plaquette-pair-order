import FH.J39_Obs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J39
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


def signal (Q : Box) (k cp : ℕ) (o : Site) (E : Patch) (lam : Record)
    (t : ℝ) (ℓ : List Ev) (i : Draw Q.s k cp) : Prop :=
  let V := plot Q k cp o i t
  ¬ Mobile (E.sites V) (wordAt lam.wlo (J10.parent lam ℓ) (V.t0+E.t))

lemma sum (Q : Box) (k cp : ℕ) (o : Site) (E : Patch) (lam : Record)
    (t : ℝ) (ℓ : List Ev) :
    ∑ i, J23.frozen E (plot Q k cp o i t) lam ℓ =
      er (DT.Free.tally (signal Q k cp o E lam t) ℓ) := by
  let p := signal Q k cp o E lam t ℓ
  change (∑ i, HX.Sh.ind (p i)) = er ((Finset.univ.filter p).card:ℝ)
  rw [ENNReal.ofReal_natCast]
  simp [HX.Sh.ind]

lemma seen (Q : Box) (k cp : ℕ) (o : Site) (E : Patch) (lam : Record) (t : ℝ) :
    DT.Free.Seen (DT.Free.tally (signal Q k cp o E lam t)) := by
  intro n ev
  have v := (Finset.measurable_sum Finset.univ
    (fun i _ => (joint o E lam (Q:=Q) (k:=k) (cp:=cp) i).meas t n ev)).ennreal_toReal
  simp only [sum,DT.Free.tally,ENNReal.ofReal_natCast,ENNReal.toReal_natCast] at v
  exact v

end FH.J39
#print axioms FH.J39.seen
