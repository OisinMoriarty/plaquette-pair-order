/-
FH.Gc7_Dom. The unmarked kernel and a common envelope for its event-count tail.
-/
import FH.Gc7_Tail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def fixed (P : Params) (g : ℝ) (Ψ : History → ℝ) (Q : Box) (lam : Record) : Density :=
  fun _ ev ts => weight P g 0 Ψ Q lam.wlo lam.whi lam.timed ts ev

def unmarked (P : Params) (g : ℝ) (y : FHG.Fld) (Ψ : History → ℝ) (Q : Box)
    (lam : Record) : Density := fun _ ev ts => tilted P g y Ψ Q lam.wlo lam.whi lam.timed ts ev

theorem fixed_mass (P : Params) (g : ℝ) (Φ : FHG.MPot) (Q : Box) (lam : Record) (ext : FHG.ExtM) :
    mass Q (fixed P g (FHG.PhiOnM Φ Q ext []) Q lam) = FHG.Zo P g 0 Φ ext Q lam := by
  simp only [mass,fixed,FHG.Zo,FHG.ZoF,FHG.kernelF,mul_one]

theorem bare_dom (hμ : |P.μ| ≤ 2) (hν : |P.ν| ≤ 6) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hh : ∀ x, |Ξ x| ≤ 3*Q.vol) (lam : Record) (n : ℕ) (ev : Fin n → FreeEvent)
    (ts : Fin n → ℝ) :
    fixed P g Ξ Q lam n ev ts ≤ E Q.vol * major (boosted P) 49 Q 0 ev := by
  let z := FHG.Fld.zero
  have h : z.nm ≤ 1/4 := by norm_num [z,FHG.Fld.zero,FHG.Fld.nm]
  have e : z.vec = 0 := by funext i;fin_cases i <;> rfl
  have k : FHG.skewF z ⟨n,ts,ev⟩ = 1 := by simp [z,FHG.skewF,FHG.Fld.zero,FHG.er]
  unfold fixed
  rw [← e]
  by_cases a : weight P g z.vec Ξ Q lam.wlo lam.whi lam.timed ts ev = 0
  · rw [a];exact zero_le _
  have j := Sc7.priced_path hμ hν hg hg1 h hh a
  rw [k,mul_one] at j
  exact j.trans (le_mul_of_one_le_left (zero_le _) (BP.E_zero ▸ E_le (vol_nn Q)))
#print axioms fixed_mass
#print axioms bare_dom
end FH.Gc7
