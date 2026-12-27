/-
  Exact change of field in the graph density, valid also when the source activity is zero.
-/
import FH.SH_MTilt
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

def work (P : Params) (F : Tilt G) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (ℓ : List Ev) :=
  let l := events lam Q G ℓ
  (ℓ.map fun y => F.mv y - mvE b y.2).sum +
  F.vert Q lam.wlo l - b 2 * (occupation Q lam.wlo l - P.ν * Q.vol)

def base (c : Case) (E : ExtM) (Q : Box) (lam : Record) (G : Graph) (b : Fin 3 → ℝ) :=
  wL c.P c.g b (PhiOnM c.Φ Q E G.marks) Q lam.wlo lam.whi (presG Q lam G)

theorem cash_eq (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) {lam : Record}
    (hp : plain lam) (G : Graph) (Fl : List Flag) (F : Tilt G) (b : Fin 3 → ℝ) (ℓ : List Ev) :
    cash rk c E Q lam G Fl F ℓ = er (c.g ^ nSrc Q G) *
      er (Real.exp (net Q G F.edge + premium Fl + work c.P F b Q lam ℓ)) *
      base c E Q lam G b ℓ * odds rk c.P c.H Fl Q lam G ℓ := by
  classical
  let l := events lam Q G ℓ
  let T := occupation Q lam.wlo l
  let Y := (ℓ.map (ampL c.P c.g b)).prod
  let Z := c.P.τ * c.P.μ * T + b 2 * (T - c.P.ν * Q.vol) + pot c.Φ E Q lam G ℓ
  have eq : base c E Q lam G b ℓ =
      if Valid Q lam G ℓ then er (Y * Real.exp Z) else 0 := by
    unfold base wL
    rw [no_caps hp]
    dsimp only
    split
    · rename_i hh
      exact (if_pos (show Valid Q lam G ℓ from hh)).symm
    · rename_i hh
      exact (if_neg (show ¬Valid Q lam G ℓ from hh)).symm
  rw [eq,cash]
  by_cases h : Valid Q lam G ℓ
  · rw [if_pos h,if_pos h,rate_prod]
    have hy : 0 ≤ Y := prod_nn _ (ampL_nn (g_nonneg c)) _
    have he : (ℓ.map fun y => F.mv y - mvE b y.2).sum + energy c E Q lam G Fl F ℓ =
        net Q G F.edge + premium Fl + work c.P F b Q lam ℓ + Z := by
      simp only [energy,work,Z,T,l]
      ring
    rw [ENNReal.ofReal_mul hy,ENNReal.ofReal_mul hy]
    have ex := congrArg (fun x => er (Real.exp x)) he
    dsimp only at ex
    rw [Real.exp_add _ (energy ..),Real.exp_add _ Z,ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le] at ex
    rw [mul_assoc _ (er Y * _) _,mul_assoc (er Y),ex]
    ac_rfl
  · rw [if_neg h,if_neg h,mul_zero,zero_mul]

theorem base_eq (c : Case) (E : ExtM) (Q : Box) (lam : Record) (G : Graph) (b : Fin 3 → ℝ)
    {n : ℕ} (ts : Fin n → ℝ) (e : Fin n → FreeEvent) :
    base c E Q lam G b (lst ts e) = weight c.P c.g b (PhiOnM c.Φ Q E G.marks)
      Q lam.wlo lam.whi (presG Q lam G) ts e :=
  (weight_wL _ _ _ _ _ _ _ _ _ _).symm

#print axioms cash_eq
#print axioms base_eq
end FH.QG.SH.MF
