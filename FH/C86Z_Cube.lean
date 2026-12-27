/-
H.8(a). From the microscopic boundary on each primitive packing to the
common exterior factor in the actual C.8 integrals and the guarded C.9
trial. The two kernels can have different supports and either numerator
can vanish. Previous trial failures remain inside the marked integral.
-/
import FH.C86Z_Span
import FH.CY_TDrift

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.C FH.CY

variable {M : PM} {F₀ : Fam M 0} {T X α : Type}
  {U : Pot M} {L : Label M 0} {n : ℕ}

/-- Profiles may be samples, differences or bin integrals. The discrepancy
belongs to a primitive witness, not just its visible marks. -/
structure Profiles (F₀ : Fam M 0) (T : Type) where
  extra : Primitive F₀ → T → ℂ
  proxy : M.Cb → M.Hist → T → ℂ
  exterior : M.Cb → M.Ext → T → ℂ

/-- Equality for the old history law with all marked primitive witnesses
fixed before the almost-everywhere quantifier. -/
def Boundary (D : Profiles F₀ T) : Prop :=
  ∀ (Q : M.Cb) (e : M.Ext) (S : Finset M.Cell) (G : ML M) (I : Finset (Primitive F₀)),
    DrDeep Q S → Pack S G I →
    ∀ᵐ ω ∂M.ker 0 Q G e, D.proxy Q ω + (∑ p ∈ I, D.extra p) = D.exterior Q e

theorem Boundary.marked {D : Profiles F₀ T} (hd : Boundary D) (Q : M.Cb) (e : M.Ext)
    {S : Finset M.Cell} {G : ML M} {m : T → ℂ}
    (hQ : DrDeep Q S) (h : Supports D.extra S G m) :
    ∀ᵐ ω ∂M.ker 0 Q G e, D.proxy Q ω + m = D.exterior Q e := by
  obtain ⟨I,hI,rfl⟩ := h
  exact hd Q e S G I hQ hI

theorem Boundary.empty {D : Profiles F₀ T} (hd : Boundary D) (Q : M.Cb) (e : M.Ext) :
    ∀ᵐ ω ∂M.ker 0 Q ∅ e, D.proxy Q ω = D.exterior Q e := by
  simpa only [add_zero] using hd.marked Q e (by simp [DrDeep]) (Supports.empty D.extra ∅)

def PotJ.Ready (P : PotJ α U) : Prop :=
  ∀ Q ω G, Summ (P.read (M.cells Q) ω G)

variable [Fintype α]

/-- Analytic inputs are required only on admitted trials that survive
the exclusion. They concern the unshifted coefficients. -/
structure CubeReady (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L)
    (q : Tr M n) (i : Fin n) (e : M.Ext) : Prop where
  den : IntJ (M.ker 0 (q.2 i) ∅ e) (insideJ W P (q.2 i) ∅)
  inner : ∀ᵐ θ : L.Θ ∂L.π,
    IntJ (M.ker 0 (q.2 i) (L.marks θ.1) e) (markedJ W P K q i θ)
  outer : IntJ L.π (innerNumJ W P K q i e)
  nz : Jet.zeroProbe (denJ W P (q.2 i) e) ≠ 0

variable [Fintype T] [Fintype X]

def InnerLaw (D : Profiles F₀ T) (v : T → X → α) (w : T → ℂ) (W W' : InnerJ α M) : Prop :=
  ∀ Q ω, Ward v w (D.proxy Q ω) (W.wi Q ω) (W'.wi Q ω)

def PotLaw (v : T → X → α) (w : T → ℂ) (P P' : PotJ α U) : Prop :=
  ∀ a ω G, Fixed v w (P.val a ω G) (P'.val a ω G)

/-- A witness is fixed at the sampled auxiliary data, before any history
or its flags are examined. The everywhere-zero branch needs no witness. -/
def MarkPoint (D : Profiles F₀ T) (v : T → X → α) (w : T → ℂ)
    (S : Finset M.Cell) (K K' : LabelJ α L) (θ : L.Θ₀) : Prop :=
  (∀ ω G s, K.val ω G θ s = 0 ∧ K'.val ω G θ s = 0) ∨
    ∃ m, Supports D.extra S (L.marks θ) m ∧
      ∀ ω G s, Ward v w m (K.val ω G θ s) (K'.val ω G θ s)

def MarkLaw (D : Profiles F₀ T) (v : T → X → α) (w : T → ℂ)
    (S : Finset M.Cell) (K K' : LabelJ α L) : Prop :=
  ∀ᵐ θ ∂L.π₀, MarkPoint D v w S K K' θ

abbrev LabelLaw (D : Profiles F₀ T) (v : T → X → α) (w : T → ℂ)
    (K K' : LabelJ α L) := MarkLaw D v w L.S K K'

variable {D : Profiles F₀ T} {v : T → X → α} {w : T → ℂ} {S : Finset M.Cell}
  {W W' : InnerJ α M} {P P' : PotJ α U} {K K' : LabelJ α L}

theorem MarkLaw.flags (h : MarkLaw D v w S K K') :
    ∀ᵐ θ : L.Θ ∂L.π, MarkPoint D v w S K K' θ.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem PotLaw.on (hu : PotLaw v w P P') (hs : P.Ready) (Q ω G) :
    Fixed v w (P.on (M.cells Q) ω G) (P'.on (M.cells Q) ω G) := by
  apply Fixed.tsum (hs Q ω G)
  intro a
  unfold PotJ.read
  split
  · exact Ward.zero v w 0
  · exact hu a ω G

theorem InnerLaw.inside (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hs : P.Ready) (Q G ω) :
    Ward v w (D.proxy Q ω) (insideJ W P Q G ω) (insideJ W' P' Q G ω) :=
  (hw Q ω).mul_fixed (hu.on hs Q ω G).exp

theorem ward_den (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hs : P.Ready) (Q e) (hi : IntJ (M.ker 0 Q ∅ e) (insideJ W P Q ∅)) :
    Ward v w (D.exterior Q e) (denJ W P Q e) (denJ W' P' Q e) := by
  apply Ward.integral hi
  filter_upwards [hd.empty Q e] with ω hω
  rw [← hω]
  exact hw.inside hu hs Q ∅ ω

theorem ward_marked (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hs : P.Ready) (q : Tr M n) (i : Fin n) (e : M.Ext) (θ : L.Θ)
    (hq : DrDeep (q.2 i) L.S) (hk : MarkPoint D v w L.S K K' θ.1) :
    ∀ᵐ ω ∂M.ker 0 (q.2 i) (L.marks θ.1) e,
      Ward v w (D.exterior (q.2 i) e) (markedJ W P K q i θ ω) (markedJ W' P' K' q i θ ω) := by
  rcases hk with h | ⟨m, hm, h⟩
  · refine ae_of_all _ fun ω => ?_
    rw [markedJ, markedJ, (h ω _ θ.2).1, (h ω _ θ.2).2, mul_zero, mul_zero, zero_mul]
    exact Ward.zero _ _ _
  · filter_upwards [hd.marked (q.2 i) e hq hm] with ω hω
    rw [← hω]
    exact ((hw.inside hu hs (q.2 i) (L.marks θ.1) ω).mul
      (h ω _ θ.2)).mul_fixed (Fixed.base v w _)

theorem ward_num (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hs : P.Ready) (hk : LabelLaw D v w K K') (q : Tr M n) (i : Fin n) (e : M.Ext)
    (hq : DrDeep (q.2 i) L.S) (hi : CubeReady W P K q i e) :
    Ward v w (D.exterior (q.2 i) e) (numJ W P K q i e) (numJ W' P' K' q i e) := by
  apply Ward.integral hi.outer
  filter_upwards [hi.inner, hk.flags] with θ hiθ hkθ
  exact Ward.integral hiθ (ward_marked hd hw hu hs q i e θ hq hkθ)

/-- The guarded C.9 trial with the true exterior of this history.
For rejected trials no nonvanishing or integrability premise is used. -/
theorem fixed_trial (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hs : P.Ready) (hk : LabelLaw D v w K K') (q : Tr M n) (i : Fin n) (ω G)
    (hq : DrDeep (q.2 i) L.S)
    (hi : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      CubeReady W P K q i (M.ext (q.2 i) ω G)) :
    Fixed v w (trialJ W P K q i ω G) (trialJ W' P' K' q i ω G) := by
  apply fixed_ratio
  intro ha
  exact ⟨(hi ha).nz, D.exterior (q.2 i) (M.ext (q.2 i) ω G),
    ward_num hd hw hu hs hk q i _ hq (hi ha), ward_den hd hw hu hs _ _ (hi ha).den⟩

#print axioms Boundary.marked
#print axioms Boundary.empty
#print axioms MarkLaw.flags
#print axioms PotLaw.on
#print axioms InnerLaw.inside
#print axioms ward_den
#print axioms ward_marked
#print axioms ward_num
#print axioms fixed_trial
end FH.C86Z
