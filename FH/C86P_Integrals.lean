/-
Eliminate the wall, support, nonvanishing and summability requirements
from the pmC step under the earlier one-rate stage inputs. This leaves only
coordinate integrability of the four probe integrations.
-/
import FH.C86P_Trials
import FH.C86P_Primitive

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P
open Classical

namespace Cube
variable {M : PM} {V E : Type} {U : Pot M} {F : C.Fam M 0} {L : Label M 0}
  {n : ℕ}

/-- Numerical inputs for one admitted trial, stated coordinatewise. -/
structure Integrals (H : Law M V E) (P : Old V E U) (A : Coef V E L)
    (q : Tr M n) (i : Fin n) (e : M.Ext) : Prop where
  den : First.IntegrableAt (M.ker 0 (q.2 i) ∅ e) (fun ω => ordinary H P (q.2 i) e ω ∅)
  aux : First.IntegrableAt L.π (inner H P A q i e)
  num : ∀ᵐ θ ∂L.π, First.IntegrableAt (M.ker 0 (q.2 i) (L.marks θ.1) e)
    (integrand H P A q i e θ)

/-- No condition on a trial which the formula does not read. -/
structure Averages (H : Law M V E) (P : Old V E U) (A : Coef V E L) (R : ℝ) : Prop where
  gain : ∀ ω G, ¬M.has (M.B L.anchor (4*R)) G →
    First.IntegrableAt (M.trLaw L.anchor R (M.nT 0 R))
      fun q => ∑ i, trial H P A q i ω G
  ae : ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ∀ ω G, ¬M.has (M.B L.anchor (4*R)) G →
    ∀ i, M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      Integrals H P A q i (M.ext (q.2 i) ω G)

def Layers.Integrable (H : Law M V E) (S : Layers V E U F) (R : ℝ) (W : ℕ) : Prop :=
  ∀ i, Elig W (F.lab i) → Averages H S.old (S.lab i) R

def Samples (c : Cst) (R₀ : ℝ) (H : Law M V E) (Z : Marks V E F) (m : ℕ) : Prop :=
  ∀ j < m, (run c R₀ H Z j).Integrable H (c.Rj R₀ j) (2^j)
end Cube

namespace Physical
set_option Elab.async false
set_option maxHeartbeats 1600000
open Cube FH.PA FH.PB FH.R6 FH.HI
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool} {k n : ℕ}
local notation "𝕄" => pmC d J P hor
local notation "ℍ" => micro d J P hor k
local notation "ρ" => markerRow (d := d) (J := J) k

variable {U : Pot (pmC d J P hor)} {L : Label (pmC d J P hor) 0} {F : C.Fam (pmC d J P hor) 0}
  {Y : Old (HI.Site d) (Link d) U} {A : Coef (HI.Site d) (Link d) L}
  {R : ℝ} {W j : ℕ}

theorem inputs [Finite U.ι] (hk : k < J)
    {q : Tr 𝕄 n} {i : Fin n} {e : (𝕄).Ext}
    (hp : Y.Agrees) (hc : Contained L) (ha : A.Cancels Link.fst Link.snd ρ)
    (hd : CY.DrDeep (q.2 i) L.S) (hne : Dint (g := 0) U 0 (q.2 i) e ≠ 0)
    (ht : Integrals ℍ Y A q i e) : Inputs ℍ Y A Link.fst Link.snd q i e := by
  refine ⟨den_ne_zero ℍ (unit P hor d J) hp hne, ht.den,
    Eventually.of_forall fun _ => First.summableAt_finite _,
    unmarked_wall hk _ _, ht.aux, ht.num,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => First.summableAt_finite _,?_⟩
  refine Eventually.of_forall fun θ => ?_
  filter_upwards [marked_wall hk e hc hd ha θ] with ω hw
  intro hn
  apply hw
  dsimp only [Cube.integrand] at hn
  rw [First.base_mul, First.base_mul] at hn
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2

theorem ready [Finite U.ι] (hk : k < J)
    (hp : Y.Agrees) (hc : Contained L) (ha : A.Cancels Link.fst Link.snd ρ)
    (hd : CY.DrTrial R L) (hne : AdmittedDen R U L)
    (ht : Averages ℍ Y A R) : Ready ℍ Y A Link.fst Link.snd R := by
  refine ⟨ht.gain,?_⟩
  filter_upwards [ht.ae, hd, hne] with q htq hdq hnq
  intro ω G hx i hi
  exact inputs hk hp hc ha (hdq i) (hnq ω G hx i hi) (htq ω G hx i hi)

theorem side [Finite U.ι] (hk : k < J) (j : ℕ)
    {S : Layers (HI.Site d) (Link d) U F} (hp : S.old.Agrees)
    (hm : S.Marked Link.fst Link.snd ρ) (hf : FiniteMass F)
    (hb : Standard U F R W) (ht : S.Integrable ℍ R W) : S.Side ℍ R W j Link.fst Link.snd := by
  haveI : Finite (Vpot U F R W j).ι := hf.elig W
  exact ⟨hb.prob, fun i he => ready hk hp (hb.contained i) (hm i) (hb.deep i he)
    (hb.den i he) (ht i he), fun _ _ _ => First.summableAt_finite _⟩

#print axioms inputs
#print axioms ready
#print axioms side
end Physical
end FH.C86P

