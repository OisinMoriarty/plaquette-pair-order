/-
Lift the entire existing C.stage recursion, prove its zero probe projection
and the conservation of the correction in H10, and pass to Q84M.TimeInput.
-/
import FH.C86P_Erase
import FH.C86P_Step

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube

variable {M : PM} {V E : Type} {F₀ : C.Fam M 0} {U : Pot M}

/-- The physical data to supply at stage zero are the responses of the
marks, including the charge lost by using the successful-site proxy. -/
abbrev Marks (V E : Type) (F₀ : C.Fam M 0) :=
  ∀ a : F₀.ι, M.Hist → ML M → (F₀.lab a).Θ₀ → (F₀.lab a).Smp → Kernels V E

def RealStart (F₀ : C.Fam M 0) : Prop :=
  ∀ a ω G θ s, ((F₀.lab a).f ω G θ s 0).im = 0

variable (c : Cst) (R₀ : ℝ) (H : Law M V E) (Z : Marks V E F₀)

/-- The index families and all base coefficients remain those of C.stage. -/
def run : (j : ℕ) → Layers V E (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2
  | 0 => ⟨⟨fun i => Empty.elim i⟩, fun a => primitive (F₀.lab a) (Z a)⟩
  | j + 1 => (run j).step H (c.Rj R₀ j) (2^j) j c.c₀ (c.eps R₀ j)

theorem run_agrees (hw : UnitDensity M) (h₀ : RealStart F₀) (j : ℕ) :
    (run c R₀ H Z j).Agrees := by
  induction j with
  | zero =>
    exact ⟨fun i => Empty.elim i, fun a => primitive_agrees _ _ (h₀ a)⟩
  | succ j ih =>
    rw [run]
    exact ih.step _ _ _ _ _ _ hw

/-- The constant subtraction in H10 has no first response. -/
def correction (P : Old V E U) (ω : M.Hist) (G : ML M) : Kernels V E :=
  (First.total fun i => P.val i ω G).dir

theorem correction_base (hw : UnitDensity M) (h₀ : RealStart F₀)
    (j : ℕ) (ω : M.Hist) (G : ML M) :
    ((First.total fun i => (run c R₀ H Z j).old.val i ω G).base : ℂ) =
      (stage c R₀ F₀ j).1.tot 0 ω G :=
  (run_agrees c R₀ H Z hw h₀ j).1.tot ω G

variable [Fintype V] [Fintype E] (src dst : E → V)

/-- Only the stages strictly below J need trial inputs. -/
def Through (J : ℕ) : Prop :=
  ∀ j < J, (run c R₀ H Z j).Side H (c.Rj R₀ j) (2^j) j src dst

theorem run_good {J : ℕ} (h : Through c R₀ H Z src dst J) :
    (run c R₀ H Z J).Good src dst := by
  induction J with
  | zero =>
    exact ⟨fun i => Empty.elim i, fun a => (primitive_good _ _ src dst).valid⟩
  | succ j ih =>
    rw [run]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).step _ _ (h j (Nat.lt_succ_self _))

theorem run_conserves {J : ℕ} (h : Through c R₀ H Z src dst J)
    (ω : M.Hist) (G : ML M)
    (hs : First.SummableAt fun i => (run c R₀ H Z J).old.val i ω G) :
    Conserves src dst (correction (run c R₀ H Z J).old ω G) :=
  neutral_iff.mp (neutral_total hs (fun i => (run_good c R₀ H Z src dst h).1 i ω G))

theorem run_on_conserves {J : ℕ} (h : Through c R₀ H Z src dst J)
    (X : Finset M.Cell) (ω : M.Hist) (G : ML M)
    (hs : First.SummableAt ((run c R₀ H Z J).old.terms X ω G)) :
    Conserves src dst (((run c R₀ H Z J).old.on X ω G).dir) :=
  neutral_iff.mp ((run_good c R₀ H Z src dst h).1.on hs)

open FH.HI FH.Q84M
variable {L : ℕ} [NeZero L] {Q : HR.Path L} {k J : ℕ}
    (𝓗 : Law M (HI.Site L) (Link L)) (𝓩 : Marks (HI.Site L) (Link L) F₀)

/-- Exact remaining identification at the path-law interface, with a
single a.e. set for the chosen versions of both primitives. The auxiliary
ordinary history is unmarked. No conservation assumption on its corrections. -/
def Represents (J : ℕ) (Q : HR.Path L) (k : ℕ) : Prop :=
  ∀ᵐ ω ∂Q.ℙ, ∃ (q : HI.Site L → ℝ) (l : List (Event (HI.Site L) (Link L))) (w : M.Hist),
    (∀ a ∈ l, a.Local Link.fst Link.snd) ∧
    (First.SummableAt fun i => (run c R₀ 𝓗 𝓩 J).old.val i w ∅) ∧
    SameCell (bare q l + correction (run c R₀ 𝓗 𝓩 J).old w ∅) (cell Q k ω)

theorem run_decomposition (h : Through c R₀ 𝓗 𝓩 Link.fst Link.snd J)
    (hr : Represents c R₀ 𝓗 𝓩 J Q k) : Decomposition Q k := by
  filter_upwards [hr] with ω hω
  obtain ⟨q,l,w,he,hs,hc⟩ := hω
  exact ⟨q,l,_,he,run_conserves c R₀ 𝓗 𝓩 _ _ h w ∅ hs,hc⟩

theorem run_simultaneous (h : Through c R₀ 𝓗 𝓩 Link.fst Link.snd J)
    (hr : Represents c R₀ 𝓗 𝓩 J Q k) : Simultaneous Q k :=
  (run_decomposition c R₀ 𝓗 𝓩 h hr).simultaneous

theorem run_timeInput (h : Through c R₀ 𝓗 𝓩 Link.fst Link.snd J)
    (hr : Represents c R₀ 𝓗 𝓩 J Q k) : TimeInput Q k :=
  (run_decomposition c R₀ 𝓗 𝓩 h hr).timeInput

#print axioms run_agrees
#print axioms correction_base
#print axioms run_good
#print axioms run_conserves
#print axioms run_on_conserves
#print axioms run_decomposition
#print axioms run_simultaneous
#print axioms run_timeInput
end FH.C86P.Cube
