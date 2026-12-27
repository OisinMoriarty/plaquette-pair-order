/-
FH.W13L_AtTrial. Recover the scalar ratio with every earlier failure inside the integral.
(Copy of FH.W13_AtTrial for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Ratio
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F)
  {L : Label M g} {n : ℕ} {q : Tr M n} {i : Fin n} {e : M.Ext}
local notation "R" => c.Rj R₀ j

def Match {r : ℝ} (q : Tr M n) (i : Fin n)
    (T : LocalData α B r c ok U Ki (q.2 i) e L) : Prop :=
  ∀ᵐ θ ∂L.π, ∀ᵐ ω ∂M.ker g (q.2 i) (L.marks θ.1) e, T.N θ ω vacant = NI U L 0 q i θ ω

include hM st in
theorem const_D {r : ℝ} (T : LocalData α B r c ok U Ki (q.2 i) e L) :
    dj g (q.2 i) e T.d vacant = Dint (g := g) U 0 (q.2 i) e := by
  unfold dj intJ Dint
  refine integral_congr_ae (T.const.mono fun ω he => ?_)
  dsimp only
  rw [he, hM.balg.wi0, one_mul, Complex.ofReal_exp]
  congr 1
  have hz := on_real st.pot (M.cells (q.2 i)) ω ∅ 0
  simp only [Pi.zero_apply, Complex.ofReal_zero] at hz
  exact Complex.ext rfl hz.symm

theorem const_N {r : ℝ} {T : LocalData α B r c ok U Ki (q.2 i) e L}
    (h : Match q i T) : nj (q.2 i) e L T.N vacant = Nint U L 0 q i e := by
  unfold nj intJ Nint
  exact integral_congr_ae (h.mono fun _ hθ => integral_congr_ae hθ)

variable (hok : OkC ok) (hE : El mG ok agree c R₀ j L)
include hM hc th st hok hE in
theorem ratio_at_trial (hb : 0 ≤ B) (hq : TCl L.anchor R q)
    {ω : M.Hist} {G : ML M} (h : ¬ M.has (M.B L.anchor (4*R)) G)
    (ha : M.adm g (q.2 i) (M.ext (q.2 i) ω G))
    (T : LocalData α B R c ok U Ki (q.2 i) (M.ext (q.2 i) ω G) L)
    (hne : Match q i T) :
    T.jet vacant = GAi U L 0 q i ω G ∧ T.jet.nm ≤ capRatio c B R * L.book c.c₀ := by
  obtain ⟨hd,_,_,hm⟩ := ratio_total hM hc th st (hq i) ha
    (plainQ hM hc th (hq i) h ω) ⟨ω,G,rfl⟩ hok hE.o hE.S hE.r hb T
  refine ⟨?_,hm⟩
  unfold GAi LocalData.jet
  dsimp only
  rw [if_pos ha, Jet.constant_mul, Jet.recip_vacant hd, const_D hM st T, const_N hne,
    div_eq_mul_inv]

#print axioms ratio_at_trial
end FH.W13.L
