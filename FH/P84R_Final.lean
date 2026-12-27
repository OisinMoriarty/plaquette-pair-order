/-
The free slab fact for the actual model with constants uniform in L, J and
epsilon, and the field rules from the cut step and the four slab facts.
-/
import FH.P84R_Layer
import FH.P84R_Field
import FH.P84A_Offset
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model prm Pref InI Sub)
open FHGR.U FHGR.U.W
open FH.T (pull)
variable [Item3] {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

/-- The integral over all end words of u free slabs which begin at slab i. -/
def World.open_ (w : World) (A : Shift) (δ : ℝ) (i u : ℕ) : ℝ≥0∞ :=
  ∑ m, ∑ k, P84A.openOffset w.P w.Φ w.L (A.2.2+(i:ℤ)*w.L) (u*w.L) δ m k

def freeFee (τ μ₀ : ℝ) := 67+4*((|τ|)*(|μ₀|))+528*(|τ|)

omit [Item3] in
theorem halfFee_le {P : Params} {μ₀ : ℝ} (h : B.Stand μ₀ P) :
    P84A.halfFee P ≤ freeFee P.τ μ₀ := by
  obtain ⟨e0,e1,m,_⟩ := h
  have k : |P.μ| ≤ |μ₀| := by
    calc
      _ ≤ μ₀*P.ε₀ := m
      _ ≤ (|μ₀|)*P.ε₀ := mul_le_mul_of_nonneg_right (le_abs_self _) e0
      _ ≤ |μ₀| := mul_le_of_le_one_right (abs_nonneg _) e1
  have t := mul_le_mul_of_nonneg_left k (abs_nonneg P.τ)
  unfold P84A.halfFee freeFee
  rw [abs_mul]
  linarith [le_abs_self P.τ]

theorem free_model {F : Fix3} {q : Par} {μ m c μ₀ C₂ : ℝ} {b L J ℓ : ℕ} {V : Network L J → Prop}
    (hL : 2 ≤ L) (φ : FHGR.U.PotOkM q.ε₀ (Pref M₀ F q μ L))
    (r : Rates (concrete M₀ F q μ m b L J V) ℓ C₂ c μ₀)
    (A : Shift) {δ : ℝ} (d : 0 < δ) (e : δ < 1) (i : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    let w := concrete M₀ F q μ m b L J V
    w.open_ A δ i u ≤ expW (w.free (u*L) + freeFee F.X.P₀.τ μ₀*(L:ℝ)^2) := by
  intro w
  have h := P84A.openOffset_model (D:=D) (base:=base) (cst:=cst) (F:=F) (q:=q) (μ:=μ)
    hL φ d e m (A.2.2+(i:ℤ)*L) (u:=u*L) (Nat.mul_pos hu (by omega))
  refine h.trans (expW_le ?_)
  have k : P84A.halfFee (prm M₀ F q μ m) ≤ freeFee F.X.P₀.τ μ₀ :=
    halfFee_le (P:={prm M₀ F q μ m with ν := 1}) r.stand
  exact add_le_add_left (mul_le_mul_of_nonneg_right k (sq_nonneg _)) _

/-- The four slab facts at every terminal state, uniformly. -/
def LayerStep (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ b : ℕ, 2*b₀ ∣ b → 0 < b → ∀ q : Par, ∀ c > 0, ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L →
    AtScale M F { q with ε := ε } s₀ c μ m b L J →
    ∀ a : Stage (actual M F { q with ε := ε } μ m b L J), a.state.Terminal → 1 ≤ a.f →
    ∀ p : Pick (prm M F { q with ε := ε } μ m) L J (FHGR.ellOf b L)
        (radius b L F.X.P₀.K) a.R,
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ (G : FHG.Graph) (V : ℕ → ℕ → ℝ≥0∞), a.Layers p δ C₃ G V

theorem split_of_layers {M : Model} (h : LayerStep M) : SplitStep M := by
  intro F hF hτ s₀
  obtain ⟨t,h⟩ := h F hF hτ s₀
  refine ⟨t,fun b hb bp q c hc => ?_⟩
  obtain ⟨C₃,c3,L0,h⟩ := h b hb bp q c hc
  refine ⟨6*C₃,by linarith,L0,fun ε hε μ m L J hL hA a ht n p => ?_⟩
  obtain ⟨δ,d,e,G,V,k⟩ := h ε hε μ m L J hL hA a ht n p
  obtain ⟨v⟩ := Schedule.exists_schedule p δ
  exact ⟨δ,d,e,v,G,k.splits v n d e c3⟩

/-- What is left at a terminal state once the free slabs are estimated: the
opening of the time circle, one time cut with marks and tests, the spatial
opening of one marked slab, and the bare form of V on unmarked spans. -/
structure Stage.Cores {q : World} {ℓ : ℕ} (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)
    (δ C₃ : ℝ) (G : FHG.Graph) (V : ℕ → ℕ → ℝ≥0∞) : Prop where
  charge : ∀ i, q.Λ ≤ (G.edge i).charge
  valid : ∀ Q, FHG.Anchor.Inner q.L q.J Q → FHGR.U.GraphOk Q G
  opened : expW (-(q.Λ*a.G.E)) *
      FHG.ZT q.P 0 FHG.Fld.zero q.Φ q.L q.J a.G (P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R)) ≤
    expW (C₃*(q.L:ℝ)^2) * V 0 (q.J/q.L)
  cut : ∀ i j k, i < j → j < k → k ≤ q.J/q.L → V i k ≤ expW (C₃*(q.L:ℝ)^2)*(V i j*V j k)
  bare : ∀ i u, 1 ≤ u → i+u ≤ q.J/q.L → FreeSpan (p.marks δ) i (i+u) →
    V i (i+u) ≤ expW (C₃*(q.L:ℝ)^2) * q.open_ p.A δ i u
  mark : ∀ j ∈ p.marks δ, V j (j+1) ≤ expW (C₃*(q.L:ℝ)^2) * a.block p δ G j

theorem Stage.Cores.layers {q : World} {ℓ : ℕ} {a : Stage q}
    {p : Pick q.P q.L q.J ℓ q.ρ a.R} {δ C₃ E : ℝ} {G : FHG.Graph} {V : ℕ → ℕ → ℝ≥0∞}
    (h : a.Cores p δ C₃ G V) (hE : 0 ≤ E)
    (free : ∀ i u, 1 ≤ u → q.open_ p.A δ i u ≤ expW (q.free (u*q.L)+E*(q.L:ℝ)^2)) :
    a.Layers p δ (C₃+E) G V := by
  have up : expW (C₃*(q.L:ℝ)^2) ≤ expW ((C₃+E)*(q.L:ℝ)^2) :=
    expW_le (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  refine ⟨h.charge,h.valid,h.opened.trans (mul_le_mul_right' up _),
    fun i j k x y z => (h.cut i j k x y z).trans (mul_le_mul_right' up _),
    fun i u x y z => ?_,fun j m => (h.mark j m).trans (mul_le_mul_right' up _)⟩
  refine ((h.bare i u x y z).trans (mul_le_mul_left' (free i u x) _)).trans ?_
  rw [expW_add]
  exact expW_le (le_of_eq (by ring))

/-- Open statement two in its smallest form. -/
def CoreStep (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ b : ℕ, 2*b₀ ∣ b → 0 < b → ∀ q : Par, ∀ c > 0, ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L →
    AtScale M F { q with ε := ε } s₀ c μ m b L J →
    ∀ a : Stage (actual M F { q with ε := ε } μ m b L J), a.state.Terminal → 1 ≤ a.f →
    ∀ p : Pick (prm M F { q with ε := ε } μ m) L J (FHGR.ellOf b L)
        (radius b L F.X.P₀.K) a.R,
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ (G : FHG.Graph) (V : ℕ → ℕ → ℝ≥0∞), a.Cores p δ C₃ G V

theorem layers_of_cores (hD : D.Good) (hp : FHGR.Pbd M₀)
    (hc : C10T (pull rank) M₀) (hs : PrefS M₀) (h : CoreStep M₀) : LayerStep M₀ := by
  obtain ⟨Cp,_,prep⟩ := prepare_model hD hp hc hs
  intro F hF hτ s₀
  obtain ⟨t1,h1⟩ := prep F hF hτ s₀
  obtain ⟨t2,h2⟩ := h F hF hτ s₀
  refine ⟨t1.sup t2,fun b hb bp q c hc0 => ?_⟩
  obtain ⟨L1,k1⟩ := h1 b bp q
  obtain ⟨C₃,c3,L2,k2⟩ := h2 b hb bp q c hc0
  have E0 : 0 ≤ freeFee F.X.P₀.τ (2*(M₀).cμ) := by unfold freeFee; positivity
  refine ⟨C₃+freeFee F.X.P₀.τ (2*(M₀).cμ),by linarith,max L1 L2,?_⟩
  intro ε hε μ m L J hL hA a ht n p
  obtain ⟨l1,l2⟩ := max_le_iff.mp hL
  have pr := k1 ε hε.left μ m c L J l1 hA.pos hA.inI hA.sub hA.inp hA.f19 hA.pot
  obtain ⟨δ,d,e,G,V,k⟩ := k2 ε hε.right μ m L J l2 hA a ht n p
  exact ⟨δ,d,e,G,V,k.layers E0 fun i u hu =>
    free_model pr.room.L2 hA.pot (pr.rates (V:=fun _ => True) hb hA.pot) p.A d e i hu⟩

/-- The field, from the cut step and the terminal facts. -/
theorem rules_of_cores (hD : D.Good) (hp : FHGR.Pbd M₀)
    (hc : C10T (pull rank) M₀) (hs : PrefS M₀)
    (cut : CutStep M₀) (core : CoreStep M₀) :
    FH.O87.StateRules (pull (FH.W.rkF (K.rkK b₀))) M₀ :=
  rules_of_steps hD hp hc hs cut (split_of_layers (layers_of_cores hD hp hc hs core))

#print axioms free_model
#print axioms Stage.Cores.layers
#print axioms layers_of_cores
#print axioms rules_of_cores
end FH.P84R
