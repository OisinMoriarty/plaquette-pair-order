import FH.R22_Convergence
import FH.R22_BandPrice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def Controlled (c : Case) (w : Wit) (fl : FreeList) (J : Vec → Vec)
    (ε : ℝ) (o : Fin 3) (R : Box) :=
  scaled c w fl o R ^ 2 ≤ 2 * FHE.en (inner w.Q R) J * (R.vol / w.Q.vol) + ε

theorem relax (h : |r-s| ≤ Real.sqrt ε / 2) (e : 0 < ε) (p : s^2 ≤ N) :
    r^2 ≤ 2*N + ε := by
  have t := sq_le_sq₀ (abs_nonneg (r-s)) (show 0 ≤ Real.sqrt ε / 2 by positivity) |>.mpr h
  rw [sq_abs,div_pow,Real.sq_sqrt e.le] at t
  nlinarith [sq_nonneg (r-2*s)]

theorem control (h : Series rk cs ws es n U Z) (v : Represents cs ws U J)
    (y : Library cs E) (g : ℕ → τ → Box) (e : 0 < ε) (o : Fin 3) :
    ∀ᶠ w in (U : Filter Trial), ∀ i ∈ E w.1, Nested (ws w.1).Q (g w.1 i) →
      Controlled (cs w.1) (ws w.1) w.2 J ε o (g w.1 i) := by
  have u := h.data.pos
  have p : 0 < Real.sqrt ε / 4 := by positivity
  let t := Z / (Real.sqrt ε / 4)
  have ht : 0 < t := by unfold t;positivity
  let δ := (1/10)/t^2
  have d : 0 < δ := by unfold δ;positivity
  have s : t^2*(66*δ*8) ≤ 64 := by
    rw [show t^2*(66*δ*8) = 66*(1/10)*8 by unfold δ;field_simp]
    norm_num
  obtain ⟨j,x,z⟩ := all_probes h v d p o
  filter_upwards [prices h y g d ht x s o,z,
    h.selected.top.eventually (h.data.top.eventually_ge_atTop 256)] with w b a m i hi he
  have hq : H22.Thick (ws w.1).Q := ⟨(h.cube w.1).1,by rw [(h.cube w.1).2];exact m⟩
  obtain ⟨a₀,b₀,c,ec⟩ := a _ he
  rw [Controlled,mul_assoc]
  apply relax _ e (c.bound hq he v.1 o)
  refine (abs_sub_le _ _ _).trans ((add_le_add (b i hi he _ _ c) ec).trans_eq ?_)
  rw [show Z*(1/t) = Real.sqrt ε/4 by unfold t;field_simp]
  ring

#print axioms control
end FH.R22
