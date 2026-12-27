/-
FH.PF_Sng: **Step 3 of Theorem C.5** (l. "Singletons"): `trial_eq`, one trial of an eligible label `A` with all other components fixed. The factor `H` of the others reads outside `B(a_A,32R_j)`. No axioms, no `sorry`.
-/
import FH.PF_One
import FH.BR_PM
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.PB FH.R5 FH.R6 FH.BR Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
/-! ## total potentials -/
section tot
variable {R₁ : ℝ} (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) (hU : FH.C.C17 c R₀ j U) (hp : PotOkC agree c R₀ j U) (hN : ∀ a, (U.sup a).Nonempty)
include hN in
theorem nds (a : U.ι) : ¬ Disjoint (U.sup a) Finset.univ := fun h => by
  obtain ⟨z, hz⟩ := hN a; exact Finset.disjoint_left.1 h hz (Finset.mem_univ _)
include hN in
theorem tot_on (y : Fld) (ω : M.Hist) (G : ML M) : U.tot y ω G = U.on Finset.univ y ω G := tsum_congr fun a => by rw [if_neg (nds hN a)]
include hc h1 hU hp hN in
theorem val_sum {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M) : Summable fun a => ‖U.val a ω G y‖ := by
  obtain ⟨b, b0, b1, b2, -⟩ := maj hc h1 hU (fun a => (hp a).1) Finset.univ (fun _ => 1) fun _ => zero_le_one
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) b2
  obtain ⟨h3, h4⟩ := b1 a (nds hN a)
  rw [h4, one_mul]; exact toR h3 (hy.trans (del_mon hc h1 (hp a).1)) _ _
include hc h1 h2 hU hp hN in
theorem tot_bd {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M) : ‖U.tot y ω G‖ ≤ Fintype.card M.Cell := by
  rw [tot_on hN]; exact on_bd hc h1 h2 hU hp Finset.univ hy ω G
include hM hp hN in
theorem tot_meas (y : Fld) : Measurable fun p : M.Hist × ML M => U.tot y p.1 p.2 := by
  simp only [tot_on hN]; exact on_meas hM hp Finset.univ y
end tot
theorem V_ne (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (h1 : 1 ≤ R₀) : ∀ a, ((Vpot U F (c.Rj R₀ j) (2 ^ j) j).sup a).Nonempty := fun a =>
  (hM.bconn _ _ (by linarith [Rj1 hc h1 j])).1
/-! ## one trial -/
section trial
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : Start5 mG ok agree c R₀ j U F)
  (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (hN : ∀ a, (U.sup a).Nonempty) (cut : CutR M g)
  (off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')) (ev : Ev M mG g)
  {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1))
local notation "RR" => c.Rj R₀ j
local notation "VV" => Vpot U F (c.Rj R₀ j) (2 ^ j) j
/-- the density with `e^{U+V}` -/
def dn (U V : Pot M) (y : Fld) (ω : M.Hist) (G : ML M) : ℂ := M.w y ω * Complex.exp (U.tot y ω G) * Complex.exp (V.tot y ω G)
include off in
theorem mkOff (cut : CutR M g) : Off M agree := ⟨off, cut.wo_ext⟩
/-- the part of the density that is a function of the record -/
def Phi (U V : Pot M) (H : M.Hist → ML M → ℂ) (y : Fld) (Q : M.Cb) (ω : M.Hist) (G : ML M) : ℂ :=
  M.wo Q y ω * Complex.exp (offP U (M.cells Q) y ω G) * Complex.exp (offP V (M.cells Q) y ω G) * H ω G
include hM hc th hk st h4 hN cut hy in
theorem dn_split (H : M.Hist → ML M → ℂ) (Q : M.Cb) (ω : M.Hist) (G : ML M) :
    dn U VV y ω G * H ω G * Complex.exp (-(VV).on (M.cells Q) y ω G) = Phi U VV H y Q ω G * (M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G)) := by
  have cv := hc.v
  have s1 := val_sum hc th.h1 st.c17 st.pot hN (hy.trans (del_mon hc th.h1 (Nat.le_succ j))) ω G
  have hV := V17 hM hc th hk st
  have hv0 := Vok hM hc th hk st
  have hv : PotOkC agree (cV c) R₀ (j + 1) VV := hv0
  have s2 : Summable fun a => ‖(VV).val a ω G y‖ := val_sum (c := cV c) (cV_ok hc) th.h1 hV hv (V_ne hM hc th.h1) hy ω G
  unfold dn Phi
  rw [tot_split s1 (M.cells Q), tot_split s2 (M.cells Q), cut.split Q, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
  have := Complex.exp_ne_zero ((VV).on (M.cells Q) y ω G)
  field_simp
variable {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) {Go : ML M} (hGo : ∀ z ∈ Go, M.mcell z ∉ M.B (F.lab a).anchor (32 * c.Rj R₀ j))
  {H : M.Hist → ML M → ℂ} {K : ℝ≥0} (hE : EO mG g (fun ω G => dn U (Vpot U F (c.Rj R₀ j) (2 ^ j) j) y ω G * H ω G) K)
  (hH : ∀ p q : M.Hist × ML M, Same M agree (Finset.univ \ M.B (F.lab a).anchor (32 * c.Rj R₀ j)) p q → H p.1 p.2 = H q.1 q.2)
include hGo in
theorem same_go (θ : (F.lab a).Θ₀) (ω : M.Hist) (hr : ∀ ω, agree (M.B (F.lab a).anchor (32 * RR)) ω ω) : Same M agree (M.B (F.lab a).anchor (32 * RR)) (ω, (F.lab a).marks θ ∪ Go) (ω, (F.lab a).marks θ) := by
  refine ⟨hr _, ?_⟩
  show ((F.lab a).marks θ ∪ Go).filter _ = _
  rw [Finset.filter_union, (Finset.filter_eq_empty_iff (s := Go)).2 fun z hz => hGo z hz, Finset.union_empty]
/-- the integrand with the true label at trial `i` -/
def XX (U V : Pot M) (H : M.Hist → ML M → ℂ) (L : Label M g) (Go : ML M) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (θ : L.Θ) (ω : M.Hist) : ℂ :=
  dn U V y ω (L.marks θ.1 ∪ Go) * H ω (L.marks θ.1 ∪ Go) * (L.f ω (L.marks θ.1 ∪ Go) θ.1 θ.2 y * (fs g q i ω (L.marks θ.1 ∪ Go) * Complex.exp (-V.on (M.cells (q.2 i)) y ω (L.marks θ.1 ∪ Go))))
def YY (U V : Pot M) (H : M.Hist → ML M → ℂ) (L : Label M g) (Go : ML M) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) : ℂ :=
  dn U V y ω Go * H ω Go * (GAi U L y q i ω Go * Complex.exp (-V.on (M.cells (q.2 i)) y ω Go))
include hM hc th hk st h4 hy in
theorem exV {b : M.Pt} {Q : M.Cb} (hQ : TC M b RR Q) (ω : M.Hist) (G : ML M) : ‖Complex.exp (-(VV).on (M.cells Q) y ω G)‖ ≤ Real.exp 1 := by
  obtain ⟨h1, h2⟩ := Von hM hc th hk st h4 hQ hy ω G
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_neg]; exact h1.trans h2
include hM hc th hk st in
theorem fsm (n : ℕ) (i : Fin n) : Measurable fun p : Tr M n × M.Hist × ML M => fs g p.1 i p.2.1 p.2.2 := by
  have mq : ∀ i, Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have a1 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => M.I g (p.1.2 i) p.2.1 p.2.2 := fun i => (Im hM).comp (mq i)
  unfold fs
  exact (Complex.measurable_ofReal.comp (a1 i)).mul (Finset.measurable_prod _ fun l _ => Complex.measurable_ofReal.comp (measurable_const.sub (a1 l)))
include hM hc th hk st in
theorem vom (n : ℕ) (i : Fin n) : Measurable fun p : Tr M n × M.Hist × ML M => Complex.exp (-(VV).on (M.cells (p.1.2 i)) y p.2.1 p.2.2) := by
  have mq : Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact Complex.measurable_exp.comp ((on_measQ hM (Vok hM hc th hk st) y).comp mq).neg
include hM hc th in
theorem c432 (b : M.Pt) : M.B b (4 * RR) ⊆ M.B b (32 * RR) := hM.bgeo.mono _ _ _ (by linarith [Rj1 hc th.h1 j])
include hM hc th in
theorem cQ32 {b : M.Pt} {n : ℕ} {q : Tr M n} (hq : TCl b RR q) (l : Fin n) : M.cells (q.2 l) ⊆ M.B b (32 * RR) := (cells_in hM hc th (hq l)).trans (c432 hM hc th b)
include hM hc th hk st off cut hH in
theorem Phi_ext {Q : M.Cb} (cQ : M.cells Q ⊆ (M.B (F.lab a).anchor (32 * c.Rj R₀ j))) (ω ω' : M.Hist) (G G' : ML M) (h : M.ext Q ω G = M.ext Q ω' G') : Phi U VV H y Q ω G = Phi U VV H y Q ω' G' := by
  have dQ : Disjoint (Finset.univ \ (M.B (F.lab a).anchor (32 * c.Rj R₀ j))) (M.cells Q) := Finset.disjoint_left.2 fun z h1 h2 => (Finset.mem_sdiff.1 h1).2 (cQ h2)
  have o := mkOff off cut
  unfold Phi
  rw [cut.wo_ext Q y _ _ _ _ h, offP_ext o (fun a => (st.pot a).2.2.1) h, offP_ext o (fun a => (Vok hM hc th hk st a).2.2.1) h, hH (ω, G) (ω', G') (off Q _ _ _ _ h _ dQ)]
include hM hc th st hy in
theorem lo_a : LO mG agree y (F.lab a) := LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (st.lab a).1 (hy.trans (del_mon hc th.h1 (Nat.le_succ j)))
/-- the measurable version of the true integrand -/
def Xg (U V : Pot M) (H : M.Hist → ML M → ℂ) (L : Label M g) (h : (M.Hist × ML M) × L.Θ → ℂ) (Go : ML M) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (θ : L.Θ) (ω : M.Hist) : ℂ :=
  h ((ω, L.marks θ.1 ∪ Go), θ) * (fs g q i ω (L.marks θ.1 ∪ Go) * Complex.exp (-V.on (M.cells (q.2 i)) y ω (L.marks θ.1 ∪ Go)))
include hM hc th hk st ev in
theorem Xg_m {L : Label M g} (lm : Measurable L.marks) {h : (M.Hist × ML M) × L.Θ → ℂ} (mh : Measurable h) {n : ℕ} (i : Fin n) : Measurable fun p : (L.Θ × Tr M n) × M.Hist => Xg U VV H L h Go y p.1.2 i p.1.1 p.2 := by
  have mH : Measurable fun p : (L.Θ × Tr M n) × M.Hist => L.marks p.1.1.1 ∪ Go := ev.un.comp ((lm.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk measurable_const)
  have m0 : Measurable fun p : (L.Θ × Tr M n) × M.Hist => (p.1.2, p.2, L.marks p.1.1.1 ∪ Go) := (measurable_snd.comp measurable_fst).prodMk (measurable_snd.prodMk mH)
  have m1 : Measurable fun p : (L.Θ × Tr M n) × M.Hist => ((p.2, L.marks p.1.1.1 ∪ Go), p.1.1) := (measurable_snd.prodMk mH).prodMk (measurable_fst.comp measurable_fst)
  have a1 := (fsm hM hc th hk st n i).comp m0
  have a2 := (vom hM hc th hk st (y := y) n i).comp m0
  have a3 := mh.comp m1
  exact a3.mul (a1.mul a2)
include hM hc th hk st h4 hN cut off hy ha hGo hH in
theorem hX_ {n : ℕ} {q : Tr M n} (hq : TCl (F.lab a).anchor RR q) (i : Fin n) : ∀ᵐ θ ∂(F.lab a).π, ∀ ω, XX U VV H (F.lab a) Go y q i θ ω =
    ofE (q.2 i) (Phi U VV H y (q.2 i)) (M.ext (q.2 i) ω ((F.lab a).marks θ.1 ∪ Go)) * (if M.adm g (q.2 i) (M.ext (q.2 i) ω ((F.lab a).marks θ.1 ∪ Go)) then 1 else 0) * NI U (F.lab a) y q i θ ω := by
  have El := El.of hM hc th st a ha
  have SL : (F.lab a).S ⊆ (M.B (F.lab a).anchor (32 * c.Rj R₀ j)) := (S_in4 hM hc th El.S).trans (c432 hM hc th _)
  have cQ := cQ32 hM hc th hq
  obtain ⟨h, mh, eh⟩ := (lo_a hM hc th st hy (a := a)).ex
  filter_upwards [eh] with θ h1 ω
  have sg := same_go hGo (a := a) (R₀ := R₀) (c := c) (j := j) θ.1 ω fun ω => hM.lx.arefl _ ω
  have e1 := dn_split hM hc th hk st h4 hN cut hy H (q.2 i) ω ((F.lab a).marks θ.1 ∪ Go)
  have e2 : (F.lab a).f ω ((F.lab a).marks θ.1 ∪ Go) θ.1 θ.2 y = (F.lab a).f ω ((F.lab a).marks θ.1) θ.1 θ.2 y := h1.2.2 (ω, _) (ω, _) (Same.mono hM SL sg)
  have e3 : U.on (M.cells (q.2 i)) y ω ((F.lab a).marks θ.1 ∪ Go) = U.on (M.cells (q.2 i)) y ω ((F.lab a).marks θ.1) :=
    on_reads st.pot (X := M.cells (q.2 i)) (X' := (M.B (F.lab a).anchor (32 * c.Rj R₀ j))) (fun a h => (sup_in hM hc th st (hq i) a h).trans (c432 hM hc th _)) (fun h hs => Same.mono hM h hs) (p := (ω, _)) (q := (ω, _)) sg y
  have e4 : ∀ l, M.I g (q.2 l) ω ((F.lab a).marks θ.1 ∪ Go) = M.I g (q.2 l) ω ((F.lab a).marks θ.1) := fun l => by
    unfold PM.I; rw [hM.loc (q.2 l) (M.B (F.lab a).anchor (32 * c.Rj R₀ j)) (ω, (F.lab a).marks θ.1 ∪ Go) (ω, (F.lab a).marks θ.1) (cQ l) sg]
  have e5 : (if M.adm g (q.2 i) (M.ext (q.2 i) ω ((F.lab a).marks θ.1 ∪ Go)) then (1:ℂ) else 0) = ((M.I g (q.2 i) ω ((F.lab a).marks θ.1 ∪ Go) : ℝ) : ℂ) := by unfold PM.I; split_ifs <;> simp
  rw [ofE_eq (Phi_ext hM hc th hk st cut off hH (cQ i)), e5]
  unfold XX NI
  calc _ = (dn U VV y ω ((F.lab a).marks θ.1 ∪ Go) * H ω ((F.lab a).marks θ.1 ∪ Go) * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω ((F.lab a).marks θ.1 ∪ Go))) * ((F.lab a).f ω ((F.lab a).marks θ.1 ∪ Go) θ.1 θ.2 y * fs g q i ω ((F.lab a).marks θ.1 ∪ Go)) := by ring
    _ = _ := by rw [e1, e2, e3]; unfold fs; simp only [e4]; ring
include hM hc th hGo in
theorem hn4_ : ¬ M.has (M.B (F.lab a).anchor (4 * RR)) Go := fun ⟨z, h1, h2⟩ => hGo z h1 (c432 hM hc th _ h2)
include hM hc th hk st h4 hN cut off hy hGo hH in
theorem hY_ {n : ℕ} {q : Tr M n} (hq : TCl (F.lab a).anchor RR q) (i : Fin n) (ω : M.Hist) : YY U VV H (F.lab a) Go y q i ω =
    ofE (q.2 i) (Phi U VV H y (q.2 i)) (M.ext (q.2 i) ω Go) * GAi U (F.lab a) y q i ω Go * (M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω ∅)) := by
  have e1 := dn_split hM hc th hk st h4 hN cut hy H (q.2 i) ω Go
  have e3 : U.on (M.cells (q.2 i)) y ω Go = U.on (M.cells (q.2 i)) y ω ∅ :=
    on_reads st.pot (X := M.cells (q.2 i)) (X' := M.B (F.lab a).anchor (4 * RR)) (fun a h => sup_in hM hc th st (hq i) a h) (fun h hs => Same.mono hM h hs) (p := (ω, _)) (q := (ω, _)) (same_empty hM (hn4_ hM hc th hGo)) y
  rw [ofE_eq (Phi_ext hM hc th hk st cut off hH (cQ32 hM hc th hq i))]
  unfold YY
  calc _ = (dn U VV y ω Go * H ω Go * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω Go)) * GAi U (F.lab a) y q i ω Go := by ring
    _ = _ := by rw [e1, e3]; ring
include hM hc th hk st h4 hy in
theorem Xg_bd {n : ℕ} {q : Tr M n} (hq : TCl (F.lab a).anchor RR q) (i : Fin n) {h : (M.Hist × ML M) × (F.lab a).Θ → ℂ} {θ : (F.lab a).Θ} (h1 : ∀ ω G, ‖h ((ω, G), θ)‖ ≤ (F.lab a).A) (ω : M.Hist) :
    ‖Xg U VV H (F.lab a) h Go y q i θ ω‖ ≤ (F.lab a).A * (1 * Real.exp 1) := by
  have A0 : 0 ≤ (F.lab a).A := (st.lab a).1.A0
  unfold Xg; rw [norm_mul, norm_mul]
  exact mul_le_mul (h1 _ _) (mul_le_mul (fs_le q i _ _) (exV hM hc th hk st h4 hy (hq i) _ _) (norm_nonneg _) zero_le_one) (by positivity) A0
include hM hc th hk st in
theorem Yg_m (ha : Elig (2 ^ j) (F.lab a)) {n : ℕ} (i : Fin n) : Measurable fun p : Tr M n × M.Hist => GAi U (F.lab a) y p.1 i p.2 Go * Complex.exp (-(VV).on (M.cells (p.1.2 i)) y p.2 Go) := by
  have a1 := GAi_meas hM st (El.of hM hc th st a ha) y i Go
  have a2 := (vom hM hc th hk st (y := y) n i).comp ((measurable_fst (α := Tr M n) (β := M.Hist)).prodMk (measurable_snd.prodMk (measurable_const (a := Go))))
  exact a1.mul a2
include hM hc th hk st h4 hy ha hGo in
theorem Yg_bd {n : ℕ} {q : Tr M n} (hq : TCl (F.lab a).anchor RR q) (i : Fin n) (ω : M.Hist) : ‖GAi U (F.lab a) y q i ω Go * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω Go)‖ ≤ 3 * (F.lab a).book c.c₀ * Real.exp 1 := by
  have b0 : 0 ≤ (F.lab a).book c.c₀ := book0 (st.lab a).1.A0 _
  rw [norm_mul]; exact mul_le_mul (GAi_le hM hc th hk st (El.of hM hc th st a ha) hq i (hn4_ hM hc th hGo) hy) (exV hM hc th hk st h4 hy (hq i) _ _) (norm_nonneg _) (by positivity)
set_option maxHeartbeats 1000000 in
include hM hc th hk st h4 hN cut off ev hy ha hGo hE hH in
/-- **one trial**: true label = dummy -/
theorem trial_eq {n : ℕ} {q : Tr M n} (hq : TCl (F.lab a).anchor RR q) (i : Fin n) :
    ∫ θ, ∫ ω, XX U VV H (F.lab a) Go y q i θ ω ∂M.mu g ((F.lab a).marks θ.1 ∪ Go) ∂(F.lab a).π = ∫ ω, YY U VV H (F.lab a) Go y q i ω ∂M.mu g Go := by
  have El := El.of hM hc th st a ha
  have lo := lo_a hM hc th st hy (a := a)
  obtain ⟨h, mh, eh⟩ := lo.ex
  haveI := lo.prob
  have b0 : 0 ≤ (F.lab a).book c.c₀ := book0 (st.lab a).1.A0 _
  have mH : Measurable fun θ : (F.lab a).Θ => (F.lab a).marks θ.1 ∪ Go := ev.un.comp ((lo.mm.comp measurable_fst).prodMk measurable_const)
  have mE' : Measurable fun p : (F.lab a).Θ × M.Hist => dn U VV y p.2 ((F.lab a).marks p.1.1 ∪ Go) * H p.2 ((F.lab a).marks p.1.1 ∪ Go) := hE.meas.comp (measurable_snd.prodMk (mH.comp measurable_fst))
  have mX : Measurable fun p : (F.lab a).Θ × M.Hist => Xg U VV H (F.lab a) h Go y q i p.1 p.2 := by
    have := (Xg_m hM hc th hk st ev (y := y) (Go := Go) (H := H) lo.mm mh i).comp (((measurable_fst (α := (F.lab a).Θ) (β := M.Hist)).prodMk (measurable_const (a := q))).prodMk measurable_snd)
    exact this
  have PX := par ev hE (F.lab a).π (fun θ => (F.lab a).marks θ.1 ∪ Go) mH (fun θ ω => (F.lab a).f ω ((F.lab a).marks θ.1 ∪ Go) θ.1 θ.2 y * (fs g q i ω ((F.lab a).marks θ.1 ∪ Go) * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω ((F.lab a).marks θ.1 ∪ Go))))
    (Xg U VV H (F.lab a) h Go y q i) mX
    (eh.mono fun θ h1 => funext fun ω => by unfold Xg; rw [← h1.1]) (b := (F.lab a).A * (1 * Real.exp 1)) (mul_nonneg lo.A0 (by positivity))
    (eh.mono fun θ h1 ω => by
      have := Xg_bd hM hc th hk st h4 hy (H := H) (Go := Go) hq i (h := h) (θ := θ) (fun ω G => by rw [← h1.1]; exact h1.2.1 ω G) ω
      unfold Xg at this; rw [← h1.1] at this; exact this)
  have PY := Eb ev hE (G := Go) (f := fun ω => GAi U (F.lab a) y q i ω Go * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω Go)) (b := 3 * (F.lab a).book c.c₀ * Real.exp 1) (by positivity) (Yg_bd hM hc th hk st h4 hy ha hGo hq i)
    ((Yg_m hM hc th hk st ha i).comp ((measurable_const (a := q)).prodMk measurable_id))
  have mker : Measurable fun p : ML M × M.Ext => M.ker g (q.2 i) p.1 p.2 := hM.mx.mker.comp ((measurable_const (a := q.2 i)).prodMk measurable_id)
  refine raw6 (mG := mG) (agree := agree) U (F.lab a) q i ev cut.toCut mker (fun _ _ => hM.mx.kfin _ _ _) lo Go (fun z hz h => hGo z hz (cQ32 hM hc th hq i h)) (fun θ z hz => ?_) (ofE (q.2 i) (Phi U VV H y (q.2 i)))
    (XX U VV H (F.lab a) Go y q i) (fun θ ω => dn U VV y ω ((F.lab a).marks θ.1 ∪ Go) * H ω ((F.lab a).marks θ.1 ∪ Go) * Xg U VV H (F.lab a) h Go y q i θ ω)
    (mE'.mul mX) (eh.mono fun θ h1 => funext fun ω => by unfold XX Xg; rw [h1.1]) (YY U VV H (F.lab a) Go y q i) (hX_ hM hc th hk st h4 hN cut off hy ha hGo hH hq i)
    (hY_ hM hc th hk st h4 hN cut off hy hGo hH hq i) (fun e he ⟨ω, hω⟩ => ?_) PX.1 PY.1
  · have h1 := ((hq i).deep _ (El.S (lo.inside θ z hz))).2; have h2 := (hq i).s1; have := Rj0 hc th.h1 j; linarith
  · subst hω
    exact (NDle hM hc th hk st El.o El.S El.r El.k (hq i) he (plainQ hM hc th (hq i) (hn4_ hM hc th hGo) ω) hy).1
end trial
end FH.PF
#print axioms FH.PF.trial_eq
