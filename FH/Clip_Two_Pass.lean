/-
Comparison of the potentials at rate g and rate 0. The bounds of the
rate 0 system are only used on a set S₀ of histories: at rate 0 the law
does not produce free pins, so S₀ can be the records without free pins.
-/
import FH.CY_Iteration
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CYK
open FH.CY FH.C Classical FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}
variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n} {S₀ : M.Hist → Prop}

/-- As CY.Bounded, on the histories of S₀ only. -/
def Bounded₀ (S₀ : M.Hist → Prop) (L : Label M g) (y : Fld) (θ : L.Θ₀) : Prop :=
  ∀ s, Slots L s → ∀ ω G, S₀ ω → ‖L.f ω G θ s y‖ ≤ L.A

structure Basic₀ (S₀ : M.Hist → Prop) (D : Domain M) (y : Fld) (L : Label M g) : Prop where
  m : 1 ≤ L.m
  pos : 0 ≤ L.A
  inside : ∀ θ z, z ∈ L.marks θ → M.mcell z ∈ L.S
  balanced : ∀ ω G θ s, S₀ ω → L.f ω G θ s y ≠ 0 → D.balanced (L.marks θ)
  norm : ∀ᵐ θ ∂L.π₀, Bounded₀ S₀ L y θ

structure Active₀ (S₀ : M.Hist → Prop) (B R c₀ : ℝ) (y : Fld) (U : Pot M) (L : Label M g) : Prop where
  inner : ∀ {n} (q : Tr M n) (i : Fin n), ∀ᵐ θ ∂L.π, Measurable (Set.indicator {z | S₀ z} (R6.NI U L y q i θ))
  outer : ∀ {n} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M), S₀ ω →
    AEStronglyMeasurable (CY.inner U L y q i (M.ext (q.2 i) ω G)) L.π
  sum : ∀ (ω : M.Hist) (G : ML M) n, S₀ ω → Measurable fun q : Tr M n => ∑ i, GAi U L y q i ω G
  slot : ∀ {n} {q : Tr M n}, TCl L.anchor R q → ∀ i ω G, S₀ ω → ¬M.has (M.B L.anchor (4*R)) G →
    ‖GAi U L y q i ω G‖ ≤ L.A * B
  ga : ∀ ω G, S₀ ω → ‖GA U L R y ω G‖ ≤ dA R c₀ L

/-- The one-rate estimates, demanded only on the histories of S₀. -/
structure Side₀ (S₀ : M.Hist → Prop) (D : Domain M) (B R c₀ ε : ℝ) (W j : ℕ) (y : Fld) (U : Pot M) (F : Fam M g) : Prop where
  lab : ∀ a, Basic₀ S₀ D y (F.lab a)
  active : ∀ a, Elig W (F.lab a) → Active₀ S₀ B R c₀ y U (F.lab a)
  body : ∀ Q, Measurable (Set.indicator {z | S₀ z} (CY.body U Q y))
  den : ∀ {a Q}, TC M a R Q → ∀ ω G, S₀ ω → ¬M.has (M.B a (4*R)) G →
    M.net Q (M.ext Q ω G) = 0 → M.adm g Q (M.ext Q ω G) → 1 ≤ B * ‖Dint (g:=g) U y Q (M.ext Q ω G)‖
  on : ∀ {a Q}, TC M a R Q → ∀ ω G, S₀ ω → ‖U.on (M.cells Q) y ω G‖ ≤ Real.log B
  add : ∀ {a Q}, TC M a R Q → ∀ ω G, S₀ ω →
    ‖(Vpot U F R W j).on (M.cells Q) y ω G‖ ≤ Real.log B
  res : ∀ {a Q}, TC M a R Q → ∀ ω G, S₀ ω → ‖resF U F R W j Q y ω G‖ ≤ ε

structure Pass (D : Domain M) (S₀ : M.Hist → Prop) (g δ B R c₀ ε : ℝ) (W j : ℕ) (y : Fld)
    (U V : Pot M) (F : Fam M g) (F' : Fam M 0) where
  frame : Frame D g δ B R ε y
  side : Side D B R c₀ ε W j y U F
  ref : Side₀ S₀ D B R c₀ ε W j y V F'
  clean : ∀ {X ω G}, D.good X ω G → S₀ ω
  stay : ∀ {a Q ω}, TC M a R Q → S₀ ω → ∀ G A, ∀ᵐ z ∂M.ker 0 Q A (M.ext Q ω G), S₀ z
  potential : PairP D δ y U V
  fam : PairF D δ y F F'

theorem Pass.old (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω A) :
    ‖Complex.exp (U.on (M.cells Q) y ω A) - Complex.exp (V.on (M.cells Q) y ω A)‖ ≤
      fee B δ 1 := by
  rw [show fee B δ 1 = δ * B from by simp [fee]]
  refine u.frame.exp_compare (u.side.on t _ _) (u.ref.on t _ _ (u.clean p))
    (u.potential.on (fun i k => u.side.geom.near a i ?_) p)
  exact fun e => k (Disjoint.mono_right t.sub e)

theorem Pass.empty (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω G) (k : ¬M.has (M.B a (4*R)) G) :
    M.net Q (M.ext Q ω G) = 0 ∧
    (M.adm g Q (M.ext Q ω G) ↔ M.adm 0 Q (M.ext Q ω G)) :=
  u.frame.stable.tests t p (Only.empty k) (fun z hz => (Finset.notMem_empty z hz).elim) D.empty

theorem Pass.integral (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') {F₁ F₂ v w : M.Hist → ℂ} {K : ℝ} (k : 0 ≤ K)
    (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω G) (off : ¬M.has (M.B a (4*R)) G)
    (deep : Deep a R A) (bal : D.balanced A)
    (mf : Measurable F₁) (mh : Measurable (Set.indicator {z | S₀ z} F₂))
    (ef : ∀ z, F₁ z = M.wi Q y z * (Complex.exp (U.on (M.cells Q) y z A) * v z))
    (eh : ∀ z, F₂ z = M.wi Q y z * (Complex.exp (V.on (M.cells Q) y z A) * w z))
    (fv : ∀ z, ‖v z‖ ≤ K)
    (diff : ∀ z, D.good (M.B a (4*R)) z A → ‖v z - w z‖ ≤ K * fee B δ 1) :
    ‖(∫ z, F₁ z ∂M.ker g Q A (M.ext Q ω G)) -
      ∫ z, F₂ z ∂M.ker 0 Q A (M.ext Q ω G)‖ ≤ K * fee B δ 5 := by
  have c := u.frame
  obtain ⟨ii,ie⟩ := c.env t _ A bal deep (u.empty t p off).1
  have coup := c.stable.couple t p off deep
  have same : ∫ z, F₂ z ∂M.ker 0 Q A (M.ext Q ω G) =
      ∫ z, Set.indicator {z | S₀ z} F₂ z ∂M.ker 0 Q A (M.ext Q ω G) :=
    integral_congr_ae ((u.stay t (u.clean p) G A).mono fun z hz =>
      (Set.indicator_of_mem (s:={z | S₀ z}) hz F₂).symm)
  rw [same]
  refine (coup.bound c.g0 c.g1 (mul_nonneg k c.B0) (mul_nonneg k (c.nonneg 3))
    mf mh ii (ae_of_all _ fun z => ⟨norm_nonneg _,?_,?_⟩)).trans ?_
  · rw [ef,norm_mul,norm_mul,mul_comm K,mul_comm _ ‖M.wi Q y z‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (c.exp_bound (u.side.on t _ _)) (fv z) (norm_nonneg _) c.B0) (norm_nonneg _)
  · intro r
    rw [Set.indicator_of_mem (s:={z | S₀ z}) (u.clean r),ef,eh,←mul_sub,norm_mul,mul_comm _ ‖M.wi Q y z‖]
    exact mul_le_mul_of_nonneg_left
      (exp_prod c k (c.exp_bound (u.ref.on t _ _ (u.clean r))) (u.old t r) (fv z) (diff z r))
      (norm_nonneg _)
  calc
    _ ≤ (δ*(K*B)+K*fee B δ 3)*B :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right c.pay (mul_nonneg k c.B0)) le_rfl)
        ie (integral_nonneg fun _ => norm_nonneg _)
        (add_nonneg (mul_nonneg c.d0 (mul_nonneg k c.B0)) (mul_nonneg k (c.nonneg 3)))
    _ = K * ((fee B δ 1 + fee B δ 3)*B) := by rw [fee_succ _ _ 0,fee_zero];ring
    _ ≤ _ := by
      rw [fee_succ _ _ 4]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (c.raise (by decide : 1 ≤ 3) le_rfl) c.B0) k

structure AtLabel (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (L : Label M g) (L' : Label M 0) : Prop where
  link : Pair D δ y true L L'
  left : Basic D y L
  right : Basic₀ S₀ D y L'
  act : Active B R c₀ y U L
  act' : Active₀ S₀ B R c₀ y V L'
  small : L.S ⊆ M.B L.anchor (R/20)

variable {u : Pass D S₀ g δ B R c₀ ε W j y U V F F'} {θ : L.Θ} {θ' : L'.Θ}

theorem Pass.eligible (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (l : F.ι) (e : Elig W (F.lab l)) :
    AtLabel u (F.lab l) (F'.lab (u.fam.e l)) :=
  ⟨u.fam.lab l,u.side.lab l,u.ref.lab _,u.side.active l e,
    u.ref.active _ ((u.fam.lab l).elig.mp e),u.side.geom.small l e⟩

theorem Pass.denominator (u : Pass D S₀ g δ B R c₀ ε W j y U V F F') (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω G)
    (off : ¬M.has (M.B a (4*R)) G) :
    ‖Dint (g:=g) U y Q (M.ext Q ω G) - Dint (g:=0) V y Q (M.ext Q ω G)‖ ≤ fee B δ 5 := by
  have k := u.integral (zero_le_one : (0:ℝ) ≤ 1) t p off (A:=∅) (v:=fun _ => 1) (w:=fun _ => 1)
    (fun z hz => (Finset.notMem_empty z hz).elim) D.empty (u.side.body Q) (u.ref.body Q)
    (fun _ => by simp [body]) (fun _ => by simp [body]) (fun _ => norm_one.le)
    (fun _ _ => by simpa using u.frame.nonneg 1)
  simpa only [one_mul] using k

theorem Pass.in4 (r : AtLabel u L L') :
    L.S ⊆ M.B L.anchor (4*R) :=
  r.small.trans (u.side.geom.mono _ _ _ (by linarith [u.frame.R0]))

theorem AtLabel.deeps (r : AtLabel u L L') (θ : L.Θ) :
    Deep L.anchor R (L.marks θ.1) := fun _ hz => r.small (r.left.inside _ _ hz)

theorem AtLabel.multiplier (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : TCl L.anchor R q) (b : D.balanced (L.marks θ.1))
    (p : D.good (M.B L.anchor (4*R)) ω (L.marks θ.1)) (i : Fin n) :
    ‖L.f ω (L.marks θ.1) θ.1 θ.2 y * before g q i ω (L.marks θ.1) -
      L'.f ω (L.marks θ.1) θ'.1 θ'.2 y * before 0 q i ω (L.marks θ.1)‖ ≤ L.A * fee B δ 1 := by
  have c := u.frame
  have d := r.deeps θ
  rw [c.before t p (d.only u.side.geom.mono c.R0) d b i,←sub_mul,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (before_norm _ _ _ _ _)).trans ?_
  refine (h.2.2 _ _ (D.sub (u.in4 r) p) (Only.self (r.left.inside _))).trans ?_
  rw [fee_succ _ _ 0,fee_zero,mul_comm δ B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r.act.m c.d0) r.left.pos

theorem AtLabel.inner (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : TCl L.anchor R q) (i : Fin n) (p : D.good (M.B L.anchor (4*R)) ω G)
    (off : ¬M.has (M.B L.anchor (4*R)) G)
    (m : Measurable (R6.NI U L y q i θ))
    (m' : Measurable (Set.indicator {z | S₀ z} (R6.NI V L' y q i θ'))) :
    ‖CY.inner U L y q i (M.ext (q.2 i) ω G) θ -
      CY.inner V L' y q i (M.ext (q.2 i) ω G) θ'‖ ≤ L.A * fee B δ 5 := by
  by_cases b : D.balanced (L.marks θ.1)
  · unfold CY.inner
    rw [←h.1]
    refine u.integral r.left.pos (t i) p off (r.deeps θ) b
      (v:=fun z => L.f z (L.marks θ.1) θ.1 θ.2 y * before g q i z (L.marks θ.1))
      (w:=fun z => L'.f z (L.marks θ.1) θ'.1 θ'.2 y * before 0 q i z (L.marks θ.1))
      m m' (fun _ => by simp only [R6.NI,before,mul_assoc])
      (fun _ => by simp only [R6.NI,before,mul_assoc,h.1]) ?_
      (fun _ s => r.multiplier h t b s i)
    intro z
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (before_norm _ _ _ _ _)).trans (h.2.1 z _)
  have b' : ¬D.balanced (L'.marks θ'.1) := h.1 ▸ b
  have right : CY.inner V L' y q i (M.ext (q.2 i) ω G) θ' = 0 := by
    unfold CY.inner
    refine (integral_congr_ae ((u.stay (t i) (u.clean p) G _).mono fun z hz => ?_)).trans (integral_zero _ _)
    have k : L'.f z (L'.marks θ'.1) θ'.1 θ'.2 y = 0 :=
      by_contra fun v => b' (r.right.balanced z _ _ _ hz v)
    simp [R6.NI,k]
  rw [inner_zero r.left b,right,sub_zero,norm_zero]
  exact mul_nonneg r.left.pos (u.frame.nonneg _)

theorem AtLabel.numerator (r : AtLabel u L L') (t : TCl L.anchor R q) (i : Fin n)
    (p : D.good (M.B L.anchor (4*R)) ω G) (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖Nint U L y q i (M.ext (q.2 i) ω G) - Nint V L' y q i (M.ext (q.2 i) ω G)‖ ≤
      L.A * fee B δ 5 := by
  have l := law_trim (r.link.samples r.left) (r.act.inner q i) (r.act'.inner q i)
  exact law_bound l (mul_nonneg r.left.pos (u.frame.nonneg _))
    (r.act.outer q i _) (r.act'.outer q i _ _ (u.clean p)) (fun _ _ h => r.inner h.1 t i p off h.2.1 h.2.2)

theorem AtLabel.ratio (r : AtLabel u L L') (t : TCl L.anchor R q) (i : Fin n)
    (p : D.good (M.B L.anchor (4*R)) ω G) (off : ¬M.has (M.B L.anchor (4*R)) G) :
    ‖GAi U L y q i ω G - GAi V L' y q i ω G‖ ≤ L.A * fee B δ 8 := by
  have eq := (u.empty (t i) p off).2
  by_cases h : M.adm g (q.2 i) (M.ext (q.2 i) ω G)
  · have h' := eq.mp h
    have qk := r.act'.slot (q:=q) (r.link.anchor ▸ t) i ω G (u.clean p) (r.link.anchor ▸ off)
    simp only [GAi,if_pos h,if_pos h',←r.link.A] at qk ⊢
    exact ratio_bound u.frame r.left.pos
      (u.side.den (t i) _ _ off (u.empty (t i) p off).1 h)
      (u.ref.den (t i) _ _ (u.clean p) off (u.empty (t i) p off).1 h') qk (r.numerator t i p off)
      (u.denominator (t i) p off)
  have h' := mt eq.mpr h
  simpa [GAi,h,h'] using mul_nonneg r.left.pos (u.frame.nonneg 8)

end FH.CYK
