/-
Eligibility and 3R localization use only the preceding estimates,
not the current local comparison or its conclusion.
-/
import FH.Clip_NP_Inset_Local
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6
open FH.R5 (TC TCl Ok5)
open FH FH.C FH.PB FH.BR FH.B Classical

variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : 1 ≤ R₀)
    (st : CN.Pre5 mG ok agree c R₀ j U F) (hp : 200 * c.Rj R₀ j ≤ M.per)
include hM hc th st hp in
theorem eligible (a : F.ι) (ha : Elig (2 ^ j) (F.lab a)) : CN.El mG ok agree c R₀ j (F.lab a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (st.lab a).2
  have R0 := Rj0 hc th j
  refine ⟨(st.lab a).1, hM.geo.bary _ _ (st.lab a).1.conn (Rj_ge0 hc th j) hp (h2.trans ?_), fun i => ⟨(h5 i).1, (h5 i).2.trans (div_le_div_of_nonneg_left R0.le (by linarith [hc.K1]) hc.r.2.1)⟩, st.okm a⟩
  have h6 : ((F.lab a).m : ℝ) / 2 ^ j ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; have : (F.lab a).m < 2 * 2 ^ j := ha
    exact_mod_cast this.le
  nlinarith
include hM hc th st in
theorem sup_in {Q : M.Cb} {b : M.Pt} (hQ : TC M b (c.Rj R₀ j) Q) (a : U.ι) (h : ¬ Disjoint (U.sup a) (M.cells Q)) : U.sup a ⊆ M.B b (3 * c.Rj R₀ j) := fun z hz => by
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 h
  have R0 := Rj0 hc th j
  have r1 := Rj0 hc th (U.gen a)
  have d1 : M.dist w z ≤ c.Rj R₀ j := by
    refine (dist_le_diam h1 hz).trans ((st.pot a).2.1.trans ?_)
    have h3 : c.ϱ * c.Rj R₀ (U.gen a) ≤ c.Rj R₀ j := by rw [← Rj_succ' hc th]; exact Rj_mon hc th (st.pot a).1
    have := hc.r.1; nlinarith
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w z (by linarith) (by linarith) (hQ.sub h2) d1)
include hM hc th in
theorem cells_in {Q : M.Cb} {b : M.Pt} (hQ : TC M b (c.Rj R₀ j) Q) : M.cells Q ⊆ M.B b (3 * c.Rj R₀ j) := hQ.sub.trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th j]))
include hM hc th in
theorem S_sub {b : M.Pt} {S : Finset M.Cell} (h : S ⊆ M.B b (c.Rj R₀ j / 20)) : S ⊆ M.B b (3 * c.Rj R₀ j) := h.trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th j]))

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.eligible
#print axioms FH.RiskH.NP.Inset.sup_in
