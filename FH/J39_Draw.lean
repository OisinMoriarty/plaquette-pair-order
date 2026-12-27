import FH.J38_Law
import FH.DT_FreeRadius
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


def site (Q : Box) (k cp : ℕ) (o : Site) (E : Patch) (j : ℕ) (i : Draw Q.s k cp) :=
  let V := plot Q k cp o i 0
  DT.Free.mark (V.x1+E.x) (V.x2+E.y) (2^j)

lemma base_cancel (h : 1 ≤ cp) {x y : ℕ} (s : ℤ)
    (e : J12.base cp s x = J12.base cp s y) : x = y := by
  have v : (cp:ℤ) ≠ 0 := by positivity
  unfold J12.base at e
  exact_mod_cast mul_left_cancel₀ v (add_left_cancel e)

lemma inject (h : 1 ≤ cp) (o : Site) (E : Patch) (j : ℕ) :
    Function.Injective (fun i : Draw Q.s k cp => (site Q k cp o E j i,i.2.2.val)) := by
  rintro ⟨x,y,t⟩ ⟨u,v,w⟩ e
  simp only [site,plot,DT.Free.mark,Prod.mk.injEq,add_left_inj] at e
  exact Prod.ext (Fin.ext (base_cancel h o.1 e.1.1))
    (Prod.ext (Fin.ext (base_cancel h o.2 e.1.2)) (Fin.ext e.2))

end FH.J39
#print axioms FH.J39.inject
