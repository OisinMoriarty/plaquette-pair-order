import FH.J40_Big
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


lemma ice (s : Sample P₀ c S Q a b lam M) (rm : Room Q.s k cp)
    (cert : Certificate S Q b lam m a D τ σ cμ cP C Cb Cp M)
    (org : DT.Free.Origin m Q) (eq : Q.s = m) :
    J23.Ice S Q a b lam k cp (total (density τ C Cp Cb σ M) k cp) := by
  intro r o E dir dt hr le size inner
  let X := density τ C Cp Cb σ M
  have xp : 0 < X :=
    DT.Free.density_pos (DT.Free.certificate_gross cert) cert.hp cert.hm
  have r0 : 0 < r := by linarith
  have u : 1 ≤ Q.s^(3*S.P.σ) := Real.one_le_rpow s.size (by linarith [s.ok.exp.σpos])
  have l := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (J39.pos xp k cp).le u)
    (by positivity : 0 ≤ a^2 + r^(S.P.σ-1))
  by_cases x : 256*ratio k ≤ r
  · exact (big s rm cert org eq hr le dir dt size inner x).mono
      (fun _ _ _ => le_rfl) (ENNReal.ofReal_le_ofReal l)
  have p := (J39.small a hr s.ok.exp.σpos.le (le_of_not_ge x) xp.le cp).trans l
  refine J12.of_bound (fun i t _ => ?_)
  have f := J11.hist_mono (Q:=Q) (S:=S) (b:=b) (lam:=lam)
    (f:=fun ℓ => J23.frozen E (plot Q k cp o i t) lam ℓ)
    (g:=fun _ => 1) (fun _ => HX.Sh.ind_le _)
  rw [hist_one] at f
  exact f.trans (le_mul_of_one_le_left (zero_le _) (ENNReal.one_le_ofReal.mpr p))

end FH.J40
#print axioms FH.J40.ice
