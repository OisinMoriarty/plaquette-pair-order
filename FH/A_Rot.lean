/-
FH.A_Rot: Lemmas A.2-A.5 of the working text.md (lines 218-333). 
A.2 is proved. A.3 is proved in the matrix algebra of any finite-dimensional space, from `k P = 0`, `k R = R k = Q`.
A.4 and A.5 are statements about the concrete operators of FH.A_Model.
-/
import FH.A_Model
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace FH.A
open Matrix

/-! ## Operator norm bounds -/
section norm
variable {κ : Type} [Fintype κ] [DecidableEq κ]
/-- Hilbert norm -/
def nrm (v : κ → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖
/-- `‖B‖ ≤ c` (operator norm) -/
def OpLe (B : Matrix κ κ ℂ) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ v, nrm (B *ᵥ v) ≤ c * nrm v

theorem nrm_nonneg (v : κ → ℂ) : 0 ≤ nrm v := norm_nonneg _
theorem nrm_add (v w : κ → ℂ) : nrm (v + w) ≤ nrm v + nrm w := by
  unfold nrm; rw [WithLp.toLp_add]; exact norm_add_le _ _
theorem nrm_sub (v w : κ → ℂ) : nrm (v - w) ≤ nrm v + nrm w := by
  unfold nrm; rw [WithLp.toLp_sub]; exact norm_sub_le _ _

theorem OpLe.mul {A B : Matrix κ κ ℂ} {a b : ℝ} (hA : OpLe A a) (hB : OpLe B b) : OpLe (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← mulVec_mulVec]
  calc _ ≤ a * nrm (B *ᵥ v) := hA.2 _
    _ ≤ a * (b * nrm v) := mul_le_mul_of_nonneg_left (hB.2 v) hA.1
    _ = _ := by ring
theorem OpLe.sub {A B : Matrix κ κ ℂ} {a b : ℝ} (hA : OpLe A a) (hB : OpLe B b) : OpLe (A - B) (a + b) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [sub_mulVec]
  calc _ ≤ nrm (A *ᵥ v) + nrm (B *ᵥ v) := nrm_sub _ _
    _ ≤ a * nrm v + b * nrm v := add_le_add (hA.2 v) (hB.2 v)
    _ = _ := by ring
/-- "Each commutator costs a factor 2." -/
theorem OpLe.comm {A B : Matrix κ κ ℂ} {a b : ℝ} (hA : OpLe A a) (hB : OpLe B b) : OpLe (A * B - B * A) (2 * (a * b)) := by
  have := (hA.mul hB).sub (hB.mul hA); convert this using 1; ring

/-! ## Lemma A.2 -/
/-- a family with assigned sets; `S` = plaquettes -/
structure Fam (S κ : Type) where
  ι : Type
  fin : Fintype ι
  B : ι → Matrix κ κ ℂ
  X : ι → Finset S

attribute [instance] Fam.fin
variable {S : Type} [DecidableEq S]

/-- `‖B‖_loc ≤ β` -/
def LocLe (F : Fam S κ) (β : ℝ) : Prop :=
  ∃ c : F.ι → ℝ, (∀ i, OpLe (F.B i) (c i)) ∧ ∀ x, ∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), c i ≤ β

/-- `[B,B']`: pairs with `X ∩ X' ≠ ∅`, assigned to `X ∪ X'` -/
def Fam.br (F G : Fam S κ) : Fam S κ where
  ι := {p : F.ι × G.ι // (F.X p.1 ∩ G.X p.2).Nonempty}
  fin := by classical exact inferInstance
  B p := F.B p.1.1 * G.B p.1.2 - G.B p.1.2 * F.B p.1.1
  X p := F.X p.1.1 ∪ G.X p.1.2

theorem sum_meet {F : Fam S κ} {c : F.ι → ℝ} {β : ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), c i ≤ β) (Y : Finset S) :
    ∑ i ∈ Finset.univ.filter (fun i => (Y ∩ F.X i).Nonempty), c i ≤ Y.card * β := by
  have e : ∑ x ∈ Y, ∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), c i
      = ∑ i, ∑ x ∈ Y, if x ∈ F.X i then c i else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
  calc _ ≤ ∑ i, ∑ x ∈ Y, (if x ∈ F.X i then c i else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        have hnn : ∀ x ∈ Y, 0 ≤ (if x ∈ F.X i then c i else 0) := fun x _ => by split_ifs; exacts [hc i, le_rfl]
        split_ifs with h1
        · obtain ⟨x, hx⟩ := h1
          rw [Finset.mem_inter] at hx
          calc c i = (if x ∈ F.X i then c i else 0) := by rw [if_pos hx.2]
            _ ≤ _ := Finset.single_le_sum hnn hx.1
        · exact Finset.sum_nonneg hnn
    _ ≤ ∑ _x ∈ Y, β := by rw [← e]; exact Finset.sum_le_sum fun x _ => h x
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma A.2.** `‖[B,B']‖_loc ≤ 2(b+b')‖B‖_loc‖B'‖_loc`; the new sets have at most `b+b'-1` sites.
Evenness and connectedness are not needed for this bound; they are used for "no other pair contributes"
(`EvenDisjointCommute`) and for the new sets being connected (`conn_union`). -/
theorem A_2 (F G : Fam S κ) {β β' : ℝ} {b b' : ℕ} (hF : LocLe F β) (hG : LocLe G β')
    (hb : ∀ i, (F.X i).card ≤ b) (hb' : ∀ i, (G.X i).card ≤ b') (hβ : 0 ≤ β) (hβ' : 0 ≤ β') :
    LocLe (F.br G) (2 * (b + b') * β * β') ∧ ∀ p, ((F.br G).X p).card ≤ b + b' - 1 := by
  classical
  obtain ⟨c, hc, hcs⟩ := hF
  obtain ⟨c', hc', hcs'⟩ := hG
  have n1 := fun i => (hc i).1
  have n2 := fun i => (hc' i).1
  refine ⟨⟨fun p => 2 * (c p.1.1 * c' p.1.2), fun p => (hc _).comm (hc' _), fun x => ?_⟩, fun p => ?_⟩
  · set Pr : F.ι × G.ι → Prop := fun p => (F.X p.1 ∩ G.X p.2).Nonempty
    set f : F.ι × G.ι → ℝ := fun p => c p.1 * c' p.2
    have hf : ∀ p, 0 ≤ f p := fun p => mul_nonneg (n1 _) (n2 _)
    -- the sum over the subtype
    have h1 : ∑ p ∈ Finset.univ.filter (fun p : (F.br G).ι => x ∈ (F.br G).X p), 2 * (c p.1.1 * c' p.1.2)
        = 2 * ∑ p ∈ Finset.univ.filter (fun p : F.ι × G.ι => Pr p ∧ (x ∈ F.X p.1 ∨ x ∈ G.X p.2)), f p := by
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun p _ => p.1) (fun p hp => ?_) (fun p _ q _ h => Subtype.ext h) (fun p hp => ?_) (fun p _ => rfl)
      · have := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2, Finset.mem_union.1 this⟩
      · obtain ⟨_, h2, h3⟩ := Finset.mem_filter.1 hp
        exact ⟨⟨p, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_union.2 h3⟩, rfl⟩
    rw [h1]
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : F.ι × G.ι => Pr p ∧ (x ∈ F.X p.1 ∨ x ∈ G.X p.2)), f p
        ≤ (∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), ∑ i' ∈ Finset.univ.filter (fun i' => (F.X i ∩ G.X i').Nonempty), c i * c' i')
        + ∑ i' ∈ Finset.univ.filter (fun i' => x ∈ G.X i'), ∑ i ∈ Finset.univ.filter (fun i => (G.X i' ∩ F.X i).Nonempty), c i * c' i' := by
      have ea : (∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), ∑ i' ∈ Finset.univ.filter (fun i' => (F.X i ∩ G.X i').Nonempty), c i * c' i')
          = ∑ p : F.ι × G.ι, if x ∈ F.X p.1 ∧ Pr p then f p else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : x ∈ F.X i
        · simp only [h, if_true, true_and, Finset.sum_filter]; rfl
        · simp only [h, if_false, false_and, Finset.sum_const_zero]
      have eb : (∑ i' ∈ Finset.univ.filter (fun i' => x ∈ G.X i'), ∑ i ∈ Finset.univ.filter (fun i => (G.X i' ∩ F.X i).Nonempty), c i * c' i')
          = ∑ p : F.ι × G.ι, if x ∈ G.X p.2 ∧ Pr p then f p else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i' _ => ?_
        by_cases h : x ∈ G.X i'
        · simp only [h, if_true, true_and, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pr, f, Finset.inter_comm]
        · simp only [h, if_false, false_and, Finset.sum_const_zero]
      rw [ea, eb, ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_le_sum fun p _ => ?_
      have := hf p
      by_cases q1 : Pr p <;> by_cases q2 : x ∈ F.X p.1 <;> by_cases q3 : x ∈ G.X p.2 <;> simp [q1, q2, q3, this]
    have h3 : (∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), ∑ i' ∈ Finset.univ.filter (fun i' => (F.X i ∩ G.X i').Nonempty), c i * c' i')
        ≤ β * (b * β') := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), c i * (b * β') := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ((sum_meet n2 hcs' _).trans ?_) (n1 i)
            have : ((F.X i).card : ℝ) ≤ b := by exact_mod_cast hb i
            gcongr
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hcs x) (by positivity)
    have h4 : (∑ i' ∈ Finset.univ.filter (fun i' => x ∈ G.X i'), ∑ i ∈ Finset.univ.filter (fun i => (G.X i' ∩ F.X i).Nonempty), c i * c' i')
        ≤ (b' * β) * β' := by
      calc _ ≤ ∑ i' ∈ Finset.univ.filter (fun i' => x ∈ G.X i'), (b' * β) * c' i' := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ((sum_meet n1 hcs _).trans ?_) (n2 i)
            have : ((G.X i).card : ℝ) ≤ b' := by exact_mod_cast hb' i
            gcongr
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcs' x) (by positivity)
    nlinarith
  · have h1 := hb p.1.1; have h2 := hb' p.1.2
    have h3 := Finset.card_union_add_card_inter (F.X p.1.1) (G.X p.1.2)
    have h4 := Finset.card_pos.2 p.2
    show (F.X p.1.1 ∪ G.X p.1.2).card ≤ _
    omega

/-! ## Lemma A.3, in the algebra -/

/-- `S_X(A) = R A P - P A R` (A6) -/
def genS (R P A : Matrix κ κ ℂ) : Matrix κ κ ℂ := R * A * P - P * A * R
def offX (P A : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * A * (1 - P) + (1 - P) * A * P

/-- `[S_X(A), H₀] = -off_X A`. `k = Σ_{x∈X}h_x`; `H₀ = k + k'`, and `k'` commutes with `S` (disjoint even supports). -/
theorem A_3_comm {R P A k k' : Matrix κ κ ℂ} (h1 : k * P = 0) (h2 : P * k = 0) (h3 : k * R = 1 - P) (h4 : R * k = 1 - P)
    (h5 : genS R P A * k' = k' * genS R P A) :
    genS R P A * (k + k') - (k + k') * genS R P A = - offX P A := by
  have e : genS R P A * k - k * genS R P A = - offX P A := by
    unfold genS offX
    have a1 : R * A * P * k = 0 := by rw [mul_assoc, h2, mul_zero]
    have a2 : P * A * R * k = P * A * (1 - P) := by rw [mul_assoc, h4]
    have a3 : k * (R * A * P) = (1 - P) * A * P := by rw [← mul_assoc, ← mul_assoc, h3]
    have a4 : k * (P * A * R) = 0 := by rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul]
    rw [sub_mul, mul_sub, a1, a2, a3, a4]; abel
  rw [mul_add, add_mul, h5]
  calc _ = genS R P A * k - k * genS R P A := by abel
    _ = _ := e

/-- skew-adjoint -/
theorem A_3_skew {R P A : Matrix κ κ ℂ} (hR : Rᴴ = R) (hP : Pᴴ = P) (hA : Aᴴ = A) : (genS R P A)ᴴ = - genS R P A := by
  unfold genS
  simp only [conjTranspose_sub, conjTranspose_mul, hR, hP, hA, mul_assoc]; abel

/-! ## A.3-A.5: concrete families -/
end norm

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- operators generated by the modes at plaquettes of `X` -/
def Supp (l : Lay P I) (X : Finset P) (B : Op (P × I)) : Prop :=
  B ∈ Algebra.adjoin ℂ ({B | ∃ x ∈ X, ∃ i, B = ann l.rk (x, i) ∨ B = cre l.rk (x, i)} : Set (Op (P × I)))
/-- even: does not change the parity of the number of particles -/
def EvenOp (B : Op (P × I)) : Prop := ∀ T S, B T S ≠ 0 → T.card % 2 = S.card % 2
/-- "Even operators with disjoint supports commute" (line 226): statement. -/
def EvenDisjointCommute (l : Lay P I) : Prop :=
  ∀ X Y B C, Disjoint X Y → Supp l X B → Supp l Y C → EvenOp B → EvenOp C → B * C = C * B

/-- the projection `p_x` onto `span(|2⟩,|4⟩)` of the layer of `l`; no sign, both vectors are even -/
def pp (l : Lay P I) (d : Loc) (x : P) : Op (P × I) := fun T S =>
  if (∀ m : P × I, (∀ i, m ≠ (x, l.emb i)) → (m ∈ T ↔ m ∈ S)) then ∑ a : Bool, d.v a (at' l x T) * d.v a (at' l x S) else 0
/-- `b_x = |2⟩⟨4|` -/
def bb (l : Lay P I) (d : Loc) (x : P) : Op (P × I) := fun T S =>
  if (∀ m : P × I, (∀ i, m ≠ (x, l.emb i)) → (m ∈ T ↔ m ∈ S)) then d.v false (at' l x T) * d.v true (at' l x S) else 0

/-- `P_X = ∏ p_x`; the factors commute, any order gives the same product: encoded by a relation -/
def IsPX (l : Lay P I) (d : Loc) (X : Finset P) (B : Op (P × I)) : Prop :=
  ∃ xs : List P, xs.Nodup ∧ xs.toFinset = X ∧ B = (xs.map (pp l d)).prod
def kX (l : Lay P I) (d : Loc) (X : Finset P) : Op (P × I) := ∑ x ∈ X, hh l d x
/-- `R_X = (Σh_x)⁻¹Q_X`, zero on `P_X` -/
def IsRX (l : Lay P I) (d : Loc) (X : Finset P) (R : Op (P × I)) : Prop :=
  ∃ Pr, IsPX l d X Pr ∧ kX l d X * R = 1 - Pr ∧ R * kX l d X = 1 - Pr ∧ R * Pr = 0 ∧ Pr * R = 0

/-- **Lemma A.3**, concrete: for Hermitian even `A` supported in `X`. -/
def A_3 (l : Lay P I) (d : Loc) : Prop := ∀ X R Pr A c, IsRX l d X R → IsPX l d X Pr → Supp l X A → EvenOp A → Aᴴ = A →
  OpLe A c →
  (genS R Pr A)ᴴ = - genS R Pr A ∧
  genS R Pr A * (∑ x, hh l d x) - (∑ x, hh l d x) * genS R Pr A = - offX Pr A ∧
  OpLe (genS R Pr A) (c / 0.0180) ∧
  ((∀ T S, (A T S).im = 0) → ∀ T S, (genS R Pr A T S).im = 0) ∧
  (∀ s, A * (∑ x, NN l x s) = (∑ x, NN l x s) * A → genS R Pr A * (∑ x, NN l x s) = (∑ x, NN l x s) * genS R Pr A)

/-! ### The rotations on the torus -/
section torus
variable (L : ℕ) [NeZero L]
abbrev Edge := Tor L × Bool
def eset (e : Edge L) : Finset (Tor L) := {e.1, step L e.2 e.1}
def Adj (x y : Tor L) : Prop := ∃ b, y = step L b x ∨ x = step L b y
def Conn (X : Finset (Tor L)) : Prop :=
  X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj L a b) x y

variable {I : Type} [Fintype I] [DecidableEq I]
/-- chosen projections and inverses; `W_e` at the root `r` -/
structure RotData (l : Lay (Tor L) I) (d : Loc) where
  r : ℝ
  PX : Finset (Tor L) → Op (Tor L × I)
  RX : Finset (Tor L) → Op (Tor L × I)
  hP : ∀ X, IsPX l d X (PX X)
  hR : ∀ X, IsRX l d X (RX X)

variable {L} {l : Lay (Tor L) I} {d : Loc} (D : RotData L l d)
def RotData.W (e : Edge L) : Op (Tor L × I) := WW l D.r e.1 (step L e.2 e.1)
def RotData.S1e (e : Edge L) : Op (Tor L × I) := genS (D.RX (eset L e)) (D.PX (eset L e)) (D.W e)
/-- `A_{2,(e,e')} = [S_{1,e}, W_{e'} - ½ off W_{e'}]` for ordered pairs of meeting edges (A7) -/
def RotData.A2 (e e' : Edge L) : Op (Tor L × I) :=
  let B := D.W e' - (1/2 : ℂ) • offX (D.PX (eset L e')) (D.W e')
  D.S1e e * B - B * D.S1e e
def meets (e e' : Edge L) : Prop := (eset L e ∩ eset L e').Nonempty
instance (e e' : Edge L) : Decidable (meets e e') := inferInstanceAs (Decidable (Finset.Nonempty _))
def RotData.S1 : Op (Tor L × I) := ∑ e, D.S1e e
def RotData.S2 : Op (Tor L × I) := ∑ e : Edge L, ∑ e' : Edge L, if meets e e' then
  genS (D.RX (eset L e ∪ eset L e')) (D.PX (eset L e ∪ eset L e')) (D.A2 e e') else 0
def RotData.H0 (_D : RotData L l d) : Op (Tor L × I) := ∑ x, hh l d x

/-- `E = exp(S)` as a convergent series of matrices -/
def IsExp {κ : Type} [Fintype κ] [DecidableEq κ] (S E : Matrix κ κ ℂ) : Prop :=
  HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • S ^ n) E

/-- `Ĥ_r = e^{ε²S₂}e^{εS₁}He^{-εS₁}e^{-ε²S₂}` -/
def RotData.IsHr (ε : ℝ) (Hr : Op (Tor L × I)) : Prop := ∃ E1 E1' E2 E2',
  IsExp ((ε:ℂ) • D.S1) E1 ∧ IsExp (-((ε:ℂ) • D.S1)) E1' ∧ IsExp ((ε:ℂ)^2 • D.S2) E2 ∧ IsExp (-((ε:ℂ)^2 • D.S2)) E2' ∧
  Hr = E2 * E1 * (D.H0 + (ε:ℂ) • ∑ e, D.W e) * E1' * E2'

/-- products containing exactly `n` single-electron nearest-plaquette hops inside `X`; the other factors commute with
every `N_{x↑}, N_{x↓}` (Lemma A.4(3)) -/
inductive HopProd (l : Lay (Tor L) I) (X : Finset (Tor L)) : ℕ → Op (Tor L × I) → Prop
  | zero (B) : Supp l X B → (∀ x s, B * NN l x s = NN l x s * B) → HopProd l X 0 B
  | hop (x y i j s) : x ∈ X → y ∈ X → Adj L x y → HopProd l X 1 ((cc l x i s)ᴴ * cc l y j s)
  | mul (m n A B) : HopProd l X m A → HopProd l X n B → HopProd l X (m+n) (A * B)

/-- a family of degree-`n` terms: real, Hermitian, even, connected sets of at most `n+1` sites, hop-product structure -/
structure DegFam (l : Lay (Tor L) I) (n : ℕ) (F : Fam (Tor L) (Finset (Tor L × I))) : Prop where
  real : ∀ i T S, (F.B i T S).im = 0
  herm : ∀ i, (F.B i)ᴴ = F.B i
  even : ∀ i, EvenOp (F.B i)
  supp : ∀ i, Supp l (F.X i) (F.B i)
  conn : ∀ i, Conn L (F.X i)
  card : ∀ i, (F.X i).card ≤ n + 1
  hops : ∀ i, F.B i ∈ Submodule.span ℂ {B | HopProd l (F.X i) n B}

/-- **Lemma A.4.** `L ≥ 4` even, `r ∈ (1/1200,1/1000)` (`r = r_*` is not needed), `ερ < 1`, `ρ = 2520`. The families do not
depend on `ε`: they are chosen before it. Item 1 has the sum over ordered pairs. -/
def A_4 : Prop := ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ (d : Loc), d.OK → ∀ D : RotData L (lay1 L) d, 1/1200 < D.r → D.r < 1/1000 →
  ∃ V : ℕ → Fam (Tor L) (Finset (Tor L × I1)),
    (∀ n, 3 ≤ n → DegFam (lay1 L) n (V n) ∧ LocLe (V n) (0.06 * (n+1) * 2520^n)) ∧
    (∑ e : Edge L, ∑ e' : Edge L, (if meets e e' then
        D.PX (eset L e ∪ eset L e') * D.A2 e e' * D.PX (eset L e ∪ eset L e') else 0)
      = - ∑ e, D.PX (eset L e) * D.W e * D.RX (eset L e) * D.W e * D.PX (eset L e)) ∧
    ∀ ε : ℝ, 0 < ε → ε * 2520 < 1 → ∀ Hr, D.IsHr ε Hr →
      HasSum (fun n : ℕ => (ε:ℂ)^(n+3) • ∑ i, (V (n+3)).B i)
        (Hr - D.H0 - (ε:ℂ) • ∑ e, (1 - D.PX (eset L e)) * D.W e * (1 - D.PX (eset L e))
          - (ε:ℂ)^2 • ∑ e : Edge L, ∑ e' : Edge L, (if meets e e' then
              D.PX (eset L e ∪ eset L e') * D.A2 e e' * D.PX (eset L e ∪ eset L e')
              + (1 - D.PX (eset L e ∪ eset L e')) * D.A2 e e' * (1 - D.PX (eset L e ∪ eset L e')) else 0))

/-- algebra behind item 1 for `e = e'`: `P[S, W - ½ off W]P = -PWRWP` when `PWP = 0`. -/
theorem A_4_item1_same {κ : Type} [Fintype κ] [DecidableEq κ] {R Pr W : Matrix κ κ ℂ} (hPP : Pr * Pr = Pr) (h1 : R * Pr = 0) (h2 : Pr * R = 0)
    (h3 : Pr * W * Pr = 0) :
    Pr * (genS R Pr W * (W - (1/2:ℂ) • offX Pr W) - (W - (1/2:ℂ) • offX Pr W) * genS R Pr W) * Pr = - (Pr * W * R * W * Pr) := by
  have z1 : ∀ X, R * (Pr * X) = 0 := fun X => by rw [← mul_assoc, h1, zero_mul]
  have z2 : ∀ X, Pr * (R * X) = 0 := fun X => by rw [← mul_assoc, h2, zero_mul]
  have z3 : ∀ X, Pr * (W * (Pr * X)) = 0 := fun X => by rw [← mul_assoc, ← mul_assoc, h3, zero_mul]
  have z4 : ∀ X, Pr * (Pr * X) = Pr * X := fun X => by rw [← mul_assoc, hPP]
  have z3' : Pr * (W * Pr) = 0 := by rw [← mul_assoc, h3]
  unfold genS offX
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, mul_neg, neg_mul, neg_neg, smul_neg, z1, z2, z3, z4, z3', h1, h2, hPP, mul_zero, zero_mul, smul_zero, sub_zero, zero_sub, add_zero, zero_add]
  module
end torus

#print axioms A_2
#print axioms A_3_comm
#print axioms A_3_skew
#print axioms A_4_item1_same
end FH.A
