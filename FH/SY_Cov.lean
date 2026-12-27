/-
FH.SY_Cov: **the induction over the stages in C.11(c)** (l. 1268), for the abstract path model `PM`: "If `U` and the label family are covariant, then by (C8) `N_i` and `D_i` are carried to the corresponding integrals for `γA`. The barycentre is covariant. The law of `q` is invariant ... So `G_{γA}(γ·) = G_A`,
`V` is invariant, and the new label family is covariant."
`SymM M g y`: a symmetry `γ` of the model at the field `y`: maps of cells, histories, marks, a set `ok` of histories (consistent ones), and for each footprint `S` in `sm` (small ones, for which the barycentre is covariant up to periods) a map of cubes that carries the trial law about `bary S`, with a permutation of the conventions,
to the trial law about `bary (γS)`; along this map cells, records, kernels, interior densities and admission are covariant. The last is asked for EVERY cube and every history in `ok`: this is right for spatial maps. For time reversal it fails when an action has the time of a plane of the half-open dyadic grid (a null set of cubes for each history).
PROVED: `step` (one stage) and `stages_cov` (all stages). `SymM.one`: the class is not empty (identity). No axioms, no `sorry`.
-/
import FH.C_Defs
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY
open FH.C Classical
variable {M : PM} {g : ℝ} {y : Fld}
/-- a map of cubes, compatible with the maps of cells, histories and marks -/
structure CMap (M : PM) (g : ℝ) (y : Fld) (cell : M.Cell ≃ M.Cell) (hist : M.Hist ≃ᵐ M.Hist) (mk : M.Mk ↪ M.Mk) (ok : M.Hist → Prop) (φ : M.Cb ≃ᵐ M.Cb) : Prop where
  cells : ∀ Q, M.cells (φ Q) = (M.cells Q).map cell.toEmbedding
  ker : ∀ Q ω G G', ok ω → M.ker g (φ Q) (G'.map mk) (M.ext (φ Q) (hist ω) (G.map mk)) = (M.ker g Q G' (M.ext Q ω G)).map hist
  kok : ∀ Q ω G G', ok ω → ∀ᵐ ω' ∂M.ker g Q G' (M.ext Q ω G), ok ω'
  wi : ∀ Q ω, ok ω → M.wi (φ Q) y (hist ω) = M.wi Q y ω
  adm : ∀ Q ω G, ok ω → (M.adm g (φ Q) (M.ext (φ Q) (hist ω) (G.map mk)) ↔ M.adm g Q (M.ext Q ω G))
/-- **a symmetry of the path model** -/
structure SymM (M : PM) (g : ℝ) (y : Fld) where
  cell : M.Cell ≃ M.Cell
  hist : M.Hist ≃ᵐ M.Hist
  mrk : M.Mk ↪ M.Mk
  ok : M.Hist → Prop
  sm : Finset M.Cell → Prop
  mcell : ∀ z, M.mcell (mrk z) = cell (M.mcell z)
  fin : ∀ c a R, IsFiniteMeasure (M.law c a R)
  ball : ∀ S, sm S → ∀ ρ, M.B (M.bary (S.map cell.toEmbedding)) ρ = (M.B (M.bary S) ρ).map cell.toEmbedding
  law : ∀ S, sm S → ∀ R, ∃ φ, CMap M g y cell hist mrk ok φ ∧ ∃ E : Equiv.Perm M.Conv, ∀ c, (M.law c (M.bary S) R).map φ = M.law (E c) (M.bary (S.map cell.toEmbedding)) R
/-- the class is not empty -/
def SymM.one (hf : ∀ c a R, IsFiniteMeasure (M.law c a R)) : SymM M g y where
  cell := .refl _
  hist := .refl _
  mrk := .refl _
  ok _ := True
  sm _ := True
  mcell _ := rfl
  fin := hf
  ball S _ ρ := by simp
  law S _ R := ⟨.refl _, ⟨fun Q => by simp, fun Q ω G G' _ => by rw [Finset.map_refl, Finset.map_refl]; exact Measure.map_id.symm, fun _ _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial, fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩, .refl _, fun c => by rw [show S.map (Equiv.refl M.Cell).toEmbedding = S by simp]; exact Measure.map_id⟩
variable (γ : SymM M g y)
/-- image of a set of cells -/
abbrev SymM.im (X : Finset M.Cell) : Finset M.Cell := X.map γ.cell.toEmbedding
/-- covariance of a potential -/
structure PCov (U : Pot M) where
  e : Equiv.Perm U.ι
  sup : ∀ a, U.sup (e a) = γ.im (U.sup a)
  val : ∀ a ω G, γ.ok ω → U.val (e a) (γ.hist ω) (G.map γ.mrk) y = U.val a ω G y
/-- `L'` is the image of the label `L` -/
structure LCov (L L' : Label M g) where
  S : L'.S = γ.im L.S
  m : L'.m = L.m
  A : L'.A = L.A
  fs : L'.fsum = L.fsum
  f0 : IsFiniteMeasure L.π₀
  f0' : IsFiniteMeasure L'.π₀
  t0 : L.Θ₀ ≃ᵐ L'.Θ₀
  t0m : MeasurePreserving t0 L.π₀ L'.π₀
  ts : L.Smp ≃ᵐ L'.Smp
  tsm : MeasurePreserving ts (Measure.pi fun i => M.trLaw (L.x i) (L.r i) _) (Measure.pi fun i => M.trLaw (L'.x i) (L'.r i) _)
  marks : ∀ θ, L'.marks (t0 θ) = (L.marks θ).map γ.mrk
  f : ∀ ω G θ s, γ.ok ω → L'.f (γ.hist ω) (G.map γ.mrk) (t0 θ) (ts s) y = L.f ω G θ s y
/-- covariance of a family -/
structure FCov (F : Fam M g) where
  e : Equiv.Perm F.ι
  l : ∀ a, LCov γ (F.lab a) (F.lab (e a))
variable {γ}
instance trF [∀ c a R, IsFiniteMeasure (M.law c a R)] (a : M.Pt) (R : ℝ) (n : ℕ) : IsFiniteMeasure (M.trLaw a R n) := by
  unfold PM.trLaw
  have : ∀ s : Finset M.Conv, IsFiniteMeasure (∑ c ∈ s, (Measure.pi fun _ : Fin n => M.law c a R).map fun Q => ((c, Q) : Tr M n)) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; infer_instance
    | insert a s h ih => rw [Finset.sum_insert h]; infer_instance
  haveI := this Finset.univ
  exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero))
/-! ## potentials -/
lemma on_cov {U : Pot M} (u : PCov γ U) (X : Finset M.Cell) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) : U.on (γ.im X) y (γ.hist ω) (G.map γ.mrk) = U.on X y ω G := by
  unfold Pot.on
  rw [← Equiv.tsum_eq u.e]
  refine tsum_congr fun a => ?_
  rw [u.sup, u.val a ω G hω]
  exact if_congr (Finset.disjoint_map _) rfl rfl
/-! ## trials -/
lemma has_cov (X : Finset M.Cell) (G : ML M) : M.has (γ.im X) (G.map γ.mrk) ↔ M.has X G := by
  unfold PM.has
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
    rw [γ.mcell] at h
    obtain ⟨c, hc, e⟩ := Finset.mem_map.1 h
    exact ⟨w, hw, by rw [← γ.cell.injective e]; exact hc⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, Finset.mem_map_of_mem _ hz, by rw [γ.mcell]; exact Finset.mem_map_of_mem γ.cell.toEmbedding h⟩
/-- the map of trial lists -/
def trE (φ : M.Cb ≃ᵐ M.Cb) (E : Equiv.Perm M.Conv) (hE : Measurable E) (hE' : Measurable E.symm) (n : ℕ) : Tr M n ≃ᵐ Tr M n := (MeasurableEquiv.mk E hE hE').prodCongr (MeasurableEquiv.piCongrRight fun _ => φ)
/-- what the induction uses of one trial -/
structure TMap (γ : SymM M g y) (a a' : M.Pt) (R : ℝ) (n : ℕ) where
  t : Tr M n ≃ᵐ Tr M n
  φ : M.Cb ≃ᵐ M.Cb
  c : CMap M g y γ.cell γ.hist γ.mrk γ.ok φ
  e : ∀ q i, (t q).2 i = φ (q.2 i)
  p : MeasurePreserving t (M.trLaw a R n) (M.trLaw a' R n)
/-- conventions: every set is measurable -/
class DC (M : PM) : Prop where
  d : ∀ s : Set M.Conv, MeasurableSet s
theorem tmap [DC M] (γ : SymM M g y) {S : Finset M.Cell} (h : γ.sm S) (R : ℝ) (n : ℕ) : Nonempty (TMap γ (M.bary S) (M.bary (γ.im S)) R n) := by
  obtain ⟨φ, c, E, e⟩ := γ.law S h R
  haveI := γ.fin
  have hE : Measurable E := fun s _ => DC.d _
  have hE' : Measurable E.symm := fun s _ => DC.d _
  refine ⟨⟨trE φ E hE hE' n, φ, c, fun _ _ => rfl, (trE φ E hE hE' n).measurable, ?_⟩⟩
  have mc : ∀ c : M.Conv, Measurable fun Q : Fin n → M.Cb => ((c, Q) : Tr M n) := fun c => measurable_prodMk_left
  have pp : ∀ c, (Measure.pi fun _ : Fin n => M.law c (M.bary S) R).map (fun Q i => φ (Q i)) = Measure.pi fun _ : Fin n => M.law (E c) (M.bary (γ.im S)) R := fun c =>
    (measurePreserving_pi (fun _ : Fin n => M.law c (M.bary S) R) (fun _ : Fin n => M.law (E c) (M.bary (γ.im S)) R) (f := fun _ => φ) fun _ => ⟨φ.measurable, e c⟩).map_eq
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (trE φ E hE hE' n).measurable hs]
  unfold PM.trLaw
  rw [Measure.smul_apply, Measure.smul_apply, Measure.finset_sum_apply, Measure.finset_sum_apply]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun c _ => ?_
  have mp : Measurable fun (Q : Fin n → M.Cb) i => φ (Q i) := measurable_pi_lambda _ fun i => φ.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply (mc _) hs, Measure.map_apply (mc _) ((trE φ E hE hE' n).measurable hs), ← pp c, Measure.map_apply mp (mc _ hs)]
  rfl
section tr
variable {a a' : M.Pt} {R : ℝ} {n : ℕ} (T : TMap γ a a' R n)
include T
lemma I_cov (q : Tr M n) (i : Fin n) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) : M.I g ((T.t q).2 i) (γ.hist ω) (G.map γ.mrk) = M.I g (q.2 i) ω G := by
  unfold PM.I; rw [T.e]; exact if_congr (T.c.adm _ _ _ hω) rfl rfl
lemma fail_cov (q : Tr M n) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) : M.fail g (T.t q) (γ.hist ω) (G.map γ.mrk) = M.fail g q ω G := by
  unfold PM.fail; exact if_congr (forall_congr' fun i => by rw [T.e]; exact not_congr (T.c.adm _ _ _ hω)) rfl rfl
end tr
/-! ## the coefficients -/
section coef
variable {U : Pot M} (u : PCov γ U) {L L' : Label M g} (l : LCov γ L L')
include u
lemma Dint_cov {φ : M.Cb ≃ᵐ M.Cb} (c : CMap M g y γ.cell γ.hist γ.mrk γ.ok φ) (Q : M.Cb) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) :
    Dint (g := g) U y (φ Q) (M.ext (φ Q) (γ.hist ω) (G.map γ.mrk)) = Dint (g := g) U y Q (M.ext Q ω G) := by
  have k := c.ker Q ω G ∅ hω
  rw [Finset.map_empty] at k
  unfold Dint
  rw [k, γ.hist.measurableEmbedding.integral_map]
  refine integral_congr_ae ((c.kok Q ω G ∅ hω).mono fun ω' h => ?_)
  have := on_cov u (M.cells Q) h ∅
  rw [Finset.map_empty] at this
  dsimp only
  rw [c.wi Q ω' h, c.cells, this]
include l
lemma Nint_cov [∀ c a R, IsFiniteMeasure (M.law c a R)] {a a' : M.Pt} {R : ℝ} {n : ℕ} (T : TMap γ a a' R n) (q : Tr M n) (i : Fin n) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) :
    Nint U L' y (T.t q) i (M.ext (T.φ (q.2 i)) (γ.hist ω) (G.map γ.mrk)) = Nint U L y q i (M.ext (q.2 i) ω G) := by
  haveI := l.f0; haveI := l.f0'
  have mp : MeasurePreserving (l.t0.prodCongr l.ts) L.π L'.π := l.t0m.prod l.tsm
  unfold Nint
  rw [← mp.integral_comp (l.t0.prodCongr l.ts).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  show ∫ ω', _ ∂M.ker g ((T.t q).2 i) (L'.marks (l.t0 θ.1)) _ = _
  rw [T.e, l.marks, T.c.ker _ ω G _ hω, γ.hist.measurableEmbedding.integral_map]
  refine integral_congr_ae ((T.c.kok (q.2 i) ω G (L.marks θ.1) hω).mono fun ω' h => ?_)
  show M.wi (T.φ (q.2 i)) y (γ.hist ω') * Complex.exp (U.on (M.cells (T.φ (q.2 i))) y (γ.hist ω') (L'.marks (l.t0 θ.1))) * L'.f (γ.hist ω') (L'.marks (l.t0 θ.1)) (l.t0 θ.1) (l.ts θ.2) y * _ = _
  rw [T.c.wi _ ω' h, T.c.cells, l.marks, on_cov u _ h, l.f _ _ _ _ h]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← I_cov T q k h, ← l.marks]; rfl
lemma GAi_cov [∀ c a R, IsFiniteMeasure (M.law c a R)] {a a' : M.Pt} {R : ℝ} {n : ℕ} (T : TMap γ a a' R n) (q : Tr M n) (i : Fin n) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) :
    GAi U L' y (T.t q) i (γ.hist ω) (G.map γ.mrk) = GAi U L y q i ω G := by
  unfold GAi
  dsimp only
  rw [T.e]
  refine if_congr (T.c.adm _ _ _ hω) ?_ rfl
  rw [Nint_cov u l T q i hω G, Dint_cov u T.c _ hω G]
omit u in
lemma excl_cov (hs : γ.sm L.S) (R : ℝ) (ω ω' : M.Hist) (G : ML M) {z z' : ℂ} (hz : z' = z) : excl L' R ω' (G.map γ.mrk) z' = excl L R ω G z := by
  unfold excl Label.anchor
  rw [l.S, γ.ball _ hs]
  exact if_congr (has_cov _ _) rfl hz
/-- **`G_{γA}(γ·) = G_A`** -/
theorem GA_cov [DC M] (hs : γ.sm L.S) (R : ℝ) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) : GA U L' R y (γ.hist ω) (G.map γ.mrk) = GA U L R y ω G := by
  haveI := γ.fin
  unfold GA
  refine excl_cov l hs R _ _ G ?_
  unfold Label.anchor
  rw [l.S]
  obtain ⟨T⟩ := tmap γ hs R (M.nT g R)
  rw [← T.p.integral_comp T.t.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => Finset.sum_congr rfl fun i _ => GAi_cov u l T q i hω G)
end coef
/-! ## the new potential -/
lemma eligC (W : ℕ) {L L' : Label M g} (l : LCov γ L L') : Elig W L' ↔ Elig W L := by unfold Elig; rw [l.m]
/-- permutation of a subtype -/
def permSubtype {α : Type*} {p : α → Prop} (e : Equiv.Perm α) (h : ∀ a, p (e a) ↔ p a) : Equiv.Perm {a // p a} := e.subtypeEquiv fun a => (h a).symm
/-- **`V` is invariant** -/
def vcov [DC M] {U : Pot M} (u : PCov γ U) {F : Fam M g} (f : FCov γ F) (R : ℝ) (W j : ℕ) (hs : ∀ a, Elig W (F.lab a) → γ.sm (F.lab a).S) : PCov γ (Vpot U F R W j) where
  e := permSubtype f.e fun a => eligC W (f.l a)
  sup a := by
    show M.B (M.bary (F.lab (f.e a.1)).S) (4 * R) = _
    rw [(f.l a.1).S]; exact γ.ball _ (hs a.1 a.2) _
  val a ω G hω := GA_cov u (f.l a.1) (hs a.1 a.2) R hω G
def addC {U V : Pot M} (u : PCov γ U) (v : PCov γ V) : PCov γ (U.add V) where
  e := Equiv.sumCongr u.e v.e
  sup a := by cases a; exacts [u.sup _, v.sup _]
  val a ω G h := by cases a; exacts [u.val _ ω G h, v.val _ ω G h]
def zeroC : PCov γ (Pot.zero M) := ⟨.refl _, fun a => a.elim, fun a => a.elim⟩
/-! ## the new labels -/
section new
variable [DC M] {U : Pot M} (u : PCov γ U) {F : Fam M g} (f : FCov γ F) (R : ℝ) (W j : ℕ) (hs : ∀ a, Elig W (F.lab a) → γ.sm (F.lab a).S)
include u hs
lemma resF_cov {φ : M.Cb ≃ᵐ M.Cb} (c : CMap M g y γ.cell γ.hist γ.mrk γ.ok φ) (Q : M.Cb) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) (f : FCov γ F) :
    resF U F R W j (φ Q) y (γ.hist ω) (G.map γ.mrk) = resF U F R W j Q y ω G := by
  unfold resF; rw [c.cells, on_cov (vcov u f R W j hs) _ hω G]
omit [DC M] u hs in
lemma ball_l {L L' : Label M g} (l : LCov γ L L') (h : γ.sm L.S) (ρ : ℝ) : M.B L'.anchor ρ = γ.im (M.B L.anchor ρ) := by unfold Label.anchor; rw [l.S]; exact γ.ball _ h ρ
omit u hs in
/-- Kind 3 -/
theorem failedC {L L' : Label M g} (l : LCov γ L L') (h : γ.sm L.S) : Nonempty (LCov γ (failed R W L) (failed R W L')) := by
  haveI := γ.fin; haveI := l.f0; haveI := l.f0'
  obtain ⟨T⟩ := tmap γ h R (M.nT g R)
  have mp : MeasurePreserving (l.t0.prodCongr l.ts) L.π L'.π := l.t0m.prod l.tsm
  have ea : M.bary (γ.im L.S) = L'.anchor := by unfold Label.anchor; rw [l.S]
  have Tp : MeasurePreserving T.t (M.trLaw L.anchor R (M.nT g R)) (M.trLaw L'.anchor R (M.nT g R)) := by rw [← ea]; exact T.p
  refine ⟨⟨ball_l l h _, by show L'.m + W = L.m + W; rw [l.m], l.A, rfl, inferInstanceAs (IsFiniteMeasure (L.π₀.prod _)), inferInstanceAs (IsFiniteMeasure (L'.π₀.prod _)), l.t0.prodCongr l.ts, mp,
    MeasurableEquiv.piCongrRight fun _ : Unit => T.t, measurePreserving_pi (fun _ : Unit => M.trLaw L.anchor R (M.nT g R)) (fun _ : Unit => M.trLaw L'.anchor R (M.nT g R)) (f := fun _ => T.t) fun _ => Tp, fun θ => l.marks θ.1, fun ω G θ s hω => ?_⟩⟩
  show L'.f (γ.hist ω) (G.map γ.mrk) (l.t0 θ.1) (l.ts θ.2) y * (M.fail g (T.t (s ())) (γ.hist ω) (G.map γ.mrk) : ℂ) = L.f ω G θ.1 θ.2 y * (M.fail g (s ()) ω G : ℂ)
  rw [l.f _ _ _ _ hω, fail_cov T _ hω]
lemma trueF (f : FCov γ F) (ε' : ℝ) {L L' : Label M g} (l : LCov γ L L') {a a' : M.Pt} (T : TMap γ a a' R (M.nT g R)) (ω : M.Hist) (G : ML M) (θ : L.Θ₀ × Tr M (M.nT g R)) (s : L.Smp) (hω : γ.ok ω) :
    (trueRes U F R W j ε' L').f (γ.hist ω) (G.map γ.mrk) (l.t0 θ.1, T.t θ.2) (l.ts s) y = (trueRes U F R W j ε' L).f ω G θ s y := by
  have e : ∀ i, (M.I g ((T.t θ.2).2 i) (γ.hist ω) (G.map γ.mrk) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g ((T.t θ.2).2 l) (γ.hist ω) (G.map γ.mrk) : ℝ) : ℂ)) * resF U F R W j ((T.t θ.2).2 i) y (γ.hist ω) (G.map γ.mrk) =
      (M.I g (θ.2.2 i) ω G : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (θ.2.2 l) ω G : ℝ) : ℂ)) * resF U F R W j (θ.2.2 i) y ω G := fun i => by
    rw [I_cov T _ i hω, T.e, resF_cov u R W j hs T.c _ hω G f]
    congr 2
    exact Finset.prod_congr rfl fun k _ => by rw [I_cov T _ k hω]
  exact congrArg₂ (· * ·) (l.f ω G θ.1 s hω) (Finset.sum_congr rfl fun i _ => e i)
lemma dumF (f : FCov γ F) (c₀ ε' : ℝ) {L L' : Label M g} (l : LCov γ L L') (h : γ.sm L.S) {a a' : M.Pt} (T : TMap γ a a' R (M.nT g R)) (ω : M.Hist) (G : ML M) (θ : Tr M (M.nT g R)) (s s') (hω : γ.ok ω) :
    (dumRes U F R W j c₀ ε' L').f (γ.hist ω) (G.map γ.mrk) (T.t θ) s' y = (dumRes U F R W j c₀ ε' L).f ω G θ s y := by
  haveI := γ.fin
  refine excl_cov l h R ω ω G (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
  rw [GAi_cov u l T θ i hω G, T.e, resF_cov u R W j hs T.c _ hω G f]
omit [DC M] u hs in
lemma Tp_of {L L' : Label M g} (l : LCov γ L L') {n : ℕ} (T : TMap γ (M.bary L.S) (M.bary (γ.im L.S)) R n) : MeasurePreserving T.t (M.trLaw L.anchor R n) (M.trLaw L'.anchor R n) := by
  have ea : M.bary (γ.im L.S) = L'.anchor := by unfold Label.anchor; rw [l.S]
  rw [← ea]; exact T.p
/-- Kind 4 -/
theorem trueC (f : FCov γ F) (ε' : ℝ) {L L' : Label M g} (l : LCov γ L L') (h : γ.sm L.S) : Nonempty (LCov γ (trueRes U F R W j ε' L) (trueRes U F R W j ε' L')) := by
  haveI := γ.fin; haveI := l.f0; haveI := l.f0'
  obtain ⟨T⟩ := tmap γ h R (M.nT g R)
  have Tp := Tp_of R l T
  exact ⟨⟨ball_l l h _, congrArg (· + W) l.m, congrArg (· * ε') l.A, l.fs, inferInstanceAs (IsFiniteMeasure (L.π₀.prod _)), inferInstanceAs (IsFiniteMeasure (L'.π₀.prod _)),
    l.t0.prodCongr T.t, l.t0m.prod Tp, l.ts, l.tsm, fun θ => l.marks θ.1, fun ω G θ s hω => trueF u R W j hs f ε' l T ω G θ s hω⟩⟩
/-- Kind 5 -/
theorem dumC (f : FCov γ F) (c₀ ε' : ℝ) {L L' : Label M g} (l : LCov γ L L') (h : γ.sm L.S) : Nonempty (LCov γ (dumRes U F R W j c₀ ε' L) (dumRes U F R W j c₀ ε' L')) := by
  haveI := γ.fin
  obtain ⟨T⟩ := tmap γ h R (M.nT g R)
  have Tp := Tp_of R l T
  have eA : (dumRes U F R W j c₀ ε' L').A = (dumRes U F R W j c₀ ε' L).A := by
    show dA R c₀ L' * ε' = dA R c₀ L * ε'
    unfold dA Label.book; rw [l.A, l.fs]
  exact ⟨⟨ball_l l h _, congrArg (· + W) l.m, eA, rfl, inferInstanceAs (IsFiniteMeasure (M.trLaw _ _ _)), inferInstanceAs (IsFiniteMeasure (M.trLaw _ _ _)),
    T.t, Tp, MeasurableEquiv.piCongrRight fun i : Empty => i.elim, measurePreserving_pi _ _ fun i : Empty => i.elim, fun θ => rfl, fun ω G θ s hω => dumF u R W j hs f c₀ ε' l h T ω G θ s _ hω⟩⟩
/-! ### clusters -/
omit u hs in
/-- old and new particles -/
def pE (f : FCov γ F) (W : ℕ) : Equiv.Perm (Particle F W) := Equiv.sumCongr f.e (permSubtype f.e fun a => eligC W (f.l a))
omit [DC M] u hs in
lemma pE_lab (f : FCov γ F) (p : Particle F W) : Nonempty (LCov γ p.lab (pE f W p).lab) := by cases p; exacts [⟨f.l _⟩, ⟨f.l _⟩]
omit [DC M] u hs in
lemma pE_tru (f : FCov γ F) (p : Particle F W) : (pE f W p).tru = p.tru := by cases p <;> rfl
omit [DC M] u in
lemma tS_cov (f : FCov γ F) (p : Particle F W) : tS R W (pE f W p).lab = γ.im (tS R W p.lab) := by
  obtain ⟨l⟩ := pE_lab W f p
  have sm : Elig W p.lab → γ.sm p.lab.S := by cases p; exacts [hs _, hs _]
  unfold tS
  by_cases h : Elig W p.lab
  · rw [if_pos h, if_pos ((eligC W l).2 h)]; exact ball_l l (sm h) _
  · rw [if_neg h, if_neg fun h' => h ((eligC W l).1 h')]; exact l.S
/-- a particle as a label -/
theorem asC (f : FCov γ F) (c₀ : ℝ) (p : Particle F W) : Nonempty (LCov γ (p.asLabel U F R W c₀) ((pE f W p).asLabel U F R W c₀)) := by
  haveI := γ.fin
  cases p with
  | inl a => exact ⟨f.l a⟩
  | inr a =>
    have l := f.l a.1
    have h := hs a.1 a.2
    have eA : dA R c₀ (F.lab (f.e a.1)) = dA R c₀ (F.lab a.1) := by unfold dA Label.book; rw [l.A, l.fs]
    exact ⟨⟨ball_l l h _, l.m, eA, rfl, inferInstanceAs (IsFiniteMeasure (Measure.dirac ())), inferInstanceAs (IsFiniteMeasure (Measure.dirac ())), .refl _, MeasurePreserving.id _,
      MeasurableEquiv.piCongrRight fun i : Empty => i.elim, measurePreserving_pi _ _ fun i : Empty => i.elim, fun θ => rfl, fun ω G θ s hω => congrArg Neg.neg (GA_cov u l h R hω G)⟩⟩
omit [DC M] u hs in
/-- currying preserves product measures -/
lemma curry_mp {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] {X : ∀ i, κ i → Type} [∀ i k, MeasurableSpace (X i k)] (μ : ∀ i k, Measure (X i k)) [∀ i k, IsFiniteMeasure (μ i k)] :
    MeasurePreserving (MeasurableEquiv.piCurry X) (Measure.pi fun a : Σ i, κ i => μ a.1 a.2) (Measure.pi fun i => Measure.pi fun k => μ i k) := by
  refine MeasurePreserving.symm (MeasurableEquiv.piCurry X).symm ⟨(MeasurableEquiv.piCurry X).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.piCurry X).symm.measurable (MeasurableSet.univ_pi hs)]
  have e : (MeasurableEquiv.piCurry X).symm ⁻¹' Set.pi Set.univ s = Set.pi Set.univ fun i => Set.pi Set.univ fun k => s ⟨i, k⟩ := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i k => h ⟨i, k⟩, fun h a => h a.1 a.2⟩
  rw [e, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_sigma fun a : Σ i, κ i => μ a.1 a.2 (s a)).symm
omit [DC M] u hs in
lemma bi_map {n : ℕ} (t : Fin n → ML M) : (Finset.univ.biUnion fun i => (t i).map γ.mrk) = (Finset.univ.biUnion t).map γ.mrk := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, w, h, e⟩ => ⟨w, ⟨i, h⟩, e⟩, fun ⟨w, ⟨i, h⟩, e⟩ => ⟨i, w, h, e⟩⟩
omit [DC M] u hs in
lemma bi_im {n : ℕ} (t : Fin n → Finset M.Cell) : (Finset.univ.biUnion fun i => γ.im (t i)) = γ.im (Finset.univ.biUnion t) := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, w, h, e⟩ => ⟨w, ⟨i, h⟩, e⟩, fun ⟨w, ⟨i, h⟩, e⟩ => ⟨i, w, h, e⟩⟩
omit u hs [DC M] in
/-- permutation of the clusters -/
def cE (f : FCov γ F) (hs : ∀ a, Elig W (F.lab a) → γ.sm (F.lab a).S) : Equiv.Perm (CIx F R W) :=
  permSubtype (Equiv.sigmaCongrRight fun n => Equiv.piCongrRight fun _ : Fin n => pE f W) fun c => by
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · refine forall_congr' fun i => forall_congr' fun k => ?_
      have : (fun a b : Fin c.1 => ¬ Disjoint (tS R W (pE f W (c.2 a)).lab) (tS R W (pE f W (c.2 b)).lab)) = fun a b => ¬ Disjoint (tS R W (c.2 a).lab) (tS R W (c.2 b).lab) := by
        funext a b; rw [tS_cov R W hs f, tS_cov R W hs f]; exact propext (not_congr (Finset.disjoint_map _))
      show Relation.ReflTransGen (fun a b : Fin c.1 => ¬ Disjoint (tS R W (pE f W (c.2 a)).lab) (tS R W (pE f W (c.2 b)).lab)) i k ↔ _
      rw [this]
    · refine forall_congr' fun i => forall_congr' fun k => imp_congr Iff.rfl ?_
      show ((pE f W (c.2 i)).tru = true → (pE f W (c.2 k)).tru = true → Disjoint (pE f W (c.2 i)).lab.S (pE f W (c.2 k)).lab.S) ↔ _
      obtain ⟨l⟩ := pE_lab W f (c.2 i); obtain ⟨l'⟩ := pE_lab W f (c.2 k)
      rw [pE_tru, pE_tru, l.S, l'.S]
      exact imp_congr Iff.rfl (imp_congr Iff.rfl (Finset.disjoint_map _))
/-- Kind 1 -/
theorem cluC (f : FCov γ F) (c₀ : ℝ) (c : CIx F R W) : Nonempty (LCov γ (cluster U F R W c₀ c) (cluster U F R W c₀ (cE R W f hs c))) := by
  haveI := γ.fin
  have l : ∀ i, LCov γ ((c.1.2 i).asLabel U F R W c₀) ((pE f W (c.1.2 i)).asLabel U F R W c₀) := fun i => (asC u R W hs f c₀ _).some
  haveI := fun i => (l i).f0; haveI := fun i => (l i).f0'
  let P : Fin c.1.1 → Label M g := fun i => (c.1.2 i).asLabel U F R W c₀
  let P' : Fin c.1.1 → Label M g := fun i => (pE f W (c.1.2 i)).asLabel U F R W c₀
  have m1 := curry_mp (X := fun i (k : (P i).nF) => Tr M (M.nT g ((P i).r k))) fun i k => M.trLaw ((P i).x k) ((P i).r k) (M.nT g ((P i).r k))
  have m2 := curry_mp (X := fun i (k : (P' i).nF) => Tr M (M.nT g ((P' i).r k))) fun i k => M.trLaw ((P' i).x k) ((P' i).r k) (M.nT g ((P' i).r k))
  have m3 := measurePreserving_pi (fun i => Measure.pi fun k => M.trLaw ((P i).x k) ((P i).r k) (M.nT g ((P i).r k))) (fun i => Measure.pi fun k => M.trLaw ((P' i).x k) ((P' i).r k) (M.nT g ((P' i).r k))) (f := fun i => (l i).ts) fun i => (l i).tsm
  have eS : (Finset.univ.biUnion fun i => tS R W (pE f W (c.1.2 i)).lab) = γ.im (Finset.univ.biUnion fun i => tS R W (c.1.2 i).lab) := by
    simp only [tS_cov R W hs f]; exact bi_im _
  have eM : (cluster U F R W c₀ (cE R W f hs c)).m = (cluster U F R W c₀ c).m := by
    show ∑ i, (P' i).m = ∑ i, (P i).m; exact Finset.sum_congr rfl fun i _ => (l i).m
  have eA : (cluster U F R W c₀ (cE R W f hs c)).A = (cluster U F R W c₀ c).A := by
    show ((c.1.1.factorial : ℝ)⁻¹) * ∏ i, (P' i).A = ((c.1.1.factorial : ℝ)⁻¹) * ∏ i, (P i).A; rw [Finset.prod_congr rfl fun i _ => (l i).A]
  refine ⟨⟨eS, eM, eA, ?_, inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => (P i).π₀)), inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => (P' i).π₀)),
    MeasurableEquiv.piCongrRight fun i => (l i).t0, measurePreserving_pi (fun i => (P i).π₀) (fun i => (P' i).π₀) fun i => (l i).t0m,
    (MeasurableEquiv.piCurry fun i (k : (P i).nF) => Tr M (M.nT g ((P i).r k))).trans ((MeasurableEquiv.piCongrRight fun i => (l i).ts).trans (MeasurableEquiv.piCurry fun i (k : (P' i).nF) => Tr M (M.nT g ((P' i).r k))).symm),
    (m2.symm _).comp (m3.comp m1), fun θ => ?_, fun ω G θ s hω => ?_⟩⟩
  · exact (Fintype.sum_sigma fun a : Σ i, (P' i).nF => (P' a.1).r a.2 ^ (3 / 2 : ℝ)).trans ((Finset.sum_congr rfl fun i _ => (l i).fs).trans (Fintype.sum_sigma fun a : Σ i, (P i).nF => (P a.1).r a.2 ^ (3 / 2 : ℝ)).symm)
  · refine Eq.trans ?_ (bi_map fun i => (P i).marks (θ i))
    exact Finset.biUnion_congr rfl fun i _ => (l i).marks (θ i)
  · show ((c.1.1.factorial : ℂ)⁻¹) * ∏ i, (P' i).f (γ.hist ω) (G.map γ.mrk) ((l i).t0 (θ i)) ((l i).ts fun k => s ⟨i, k⟩) y = ((c.1.1.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y
    rw [Finset.prod_congr rfl fun i _ => (l i).f ω G (θ i) (fun k => s ⟨i, k⟩) hω]
/-- **the new label family is covariant** -/
theorem newC (f : FCov γ F) (c₀ ε' : ℝ) : Nonempty (FCov γ (newFam U F R W j c₀ ε')) := by
  let E3 : Equiv.Perm {a : F.ι // ¬ Elig W (F.lab a)} := permSubtype f.e fun a => not_congr (eligC W (f.l a))
  let E4 : Equiv.Perm {a : F.ι // Elig W (F.lab a)} := permSubtype f.e fun a => eligC W (f.l a)
  let e : Equiv.Perm (newFam U F R W j c₀ ε').ι := Equiv.sumCongr (cE R W f hs) (Equiv.sumCongr E3 (Equiv.prodCongr (.refl (Fin 3)) E4))
  have h : ∀ a, Nonempty (LCov γ ((newFam U F R W j c₀ ε').lab a) ((newFam U F R W j c₀ ε').lab (e a))) := by
    rintro (c | a | ⟨k, a⟩)
    · exact cluC u R W hs f c₀ c
    · exact ⟨f.l a.1⟩
    · have l := f.l a.1; have h := hs a.1 a.2
      fin_cases k
      · exact failedC R W l h
      · exact trueC u R W j hs f ε' l h
      · exact dumC u R W j hs f c₀ ε' l h
  exact ⟨⟨e, fun a => (h a).some⟩⟩
end new
/-- potential and family are covariant -/
def Cov (γ : SymM M g y) (s : Pot M × Fam M g) : Prop := Nonempty (PCov γ s.1) ∧ Nonempty (FCov γ s.2)
/-- **Theorem C.11(c), the induction** (l. 1268): if the starting family is covariant and the footprints of the labels eligible at the stages `< n` are in `sm` (Lemma C.6: diameter `≤ R_j/50`), then the potentials and families of all stages `≤ n` are covariant -/
theorem stages_cov [DC M] (γ : SymM M g y) (c : Cst) (R₀ : ℝ) (F₀ : Fam M g) (h0 : Nonempty (FCov γ F₀)) (n : ℕ)
    (hs : ∀ k < n, ∀ a, Elig (2 ^ k) ((stage c R₀ F₀ k).2.lab a) → γ.sm ((stage c R₀ F₀ k).2.lab a).S) : ∀ k ≤ n, Cov γ (stage c R₀ F₀ k) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨⟨zeroC⟩, h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨⟨u⟩, ⟨f⟩⟩ := ih (by omega)
    exact ⟨⟨addC u (vcov u f _ _ _ (hs k (by omega)))⟩, newC u _ _ _ (hs k (by omega)) f _ _⟩
/-- the consequence for the sums over the functions with a given property of the support: the form in which the prefix reads the potential -/
theorem sum_cov {U : Pot M} (u : PCov γ U) (p p' : Finset M.Cell → Prop) (hp : ∀ S, p' (γ.im S) ↔ p S) {ω : M.Hist} (hω : γ.ok ω) (G : ML M) :
    ∑' a, (if p' (U.sup a) then U.val a (γ.hist ω) (G.map γ.mrk) y else 0) = ∑' a, if p (U.sup a) then U.val a ω G y else 0 := by
  rw [← Equiv.tsum_eq u.e]
  exact tsum_congr fun a => by rw [u.sup, u.val a ω G hω]; exact if_congr (hp _) rfl rfl
end FH.SY
#print axioms FH.SY.stages_cov
#print axioms FH.SY.SymM.one
