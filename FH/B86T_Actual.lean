/-
FH.B86T_Actual. The index set of the potential of stage N is the set of pairs (stage j < N, eligible label of stage j).
Support, generation and value are those of the pair. With one Book at every stage this gives (H8), with bounds that do
not depend on the probes.
-/
import FH.W13_Torus
import FH.C86Q_NeedA
open MeasureTheory Real Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open FH FH.C FH.PB FH.BR FH.B Classical FH.R5 FH.R6 FH.R6.CN
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ stageJ)
open FH.B86A (liftA lifted)

section index
variable {M : PM} {α : Type} [Fintype α] (c : Cst) (R₀ : ℝ) (F : Fam M 0)

/-- the label at which a function of the potential was made -/
def src : ∀ N, (stage c R₀ F N).1.ι → Labels fun j => (stage c R₀ F j).2
  | 0 => fun a => Empty.elim a
  | N+1 => Sum.elim (src N) fun a => ⟨N,a⟩

variable {c R₀ F}
theorem src_lt : ∀ {N : ℕ} (a : (stage c R₀ F N).1.ι), (src c R₀ F N a).1 < N
  | 0, a => Empty.elim a
  | N+1, .inl a => (src_lt (N := N) a).trans N.lt_succ_self
  | N+1, .inr a => N.lt_succ_self

theorem src_inj : ∀ N, Function.Injective (src c R₀ F N)
  | 0 => fun a => Empty.elim a
  | N+1 => by
    rintro (a|a) (a'|a') h
    · exact congrArg Sum.inl (src_inj N h)
    · exact absurd (congrArg Sigma.fst h) (src_lt (N := N) a).ne
    · exact absurd (congrArg Sigma.fst h).symm (src_lt (N := N) a').ne
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)

theorem src_sup : ∀ {N : ℕ} (a : (stage c R₀ F N).1.ι),
    (stage c R₀ F N).1.sup a = supp c R₀ (src c R₀ F N a).2
  | 0, a => Empty.elim a
  | N+1, .inl a => src_sup (N := N) a
  | N+1, .inr a => rfl

theorem src_gen : ∀ {N : ℕ} (a : (stage c R₀ F N).1.ι), (stage c R₀ F N).1.gen a = (src c R₀ F N a).1
  | 0, a => Empty.elim a
  | N+1, .inl a => src_gen (N := N) a
  | N+1, .inr a => rfl

theorem src_val (W : InnerJ α M) (H : FamJ α F) : ∀ {N : ℕ} (a : (stage c R₀ F N).1.ι) (ω G),
    (stageJ W c R₀ H N).pot.val a ω G = correctionJ W (stageJ W c R₀ H (src c R₀ F N a).1).pot
      ((stageJ W c R₀ H (src c R₀ F N a).1).fam.lab (src c R₀ F N a).2.1) (c.Rj R₀ (src c R₀ F N a).1) ω G
  | 0, a => Empty.elim a
  | N+1, .inl a => src_val W H (N := N) a
  | N+1, .inr a => fun _ _ => rfl
end index

variable {M : PM} {c : Cst} {R₀ : ℝ} {F : Fam M 0} {h : ℕ → ℝ} {N : ℕ}

/-- the stage families with the enlarged allowance -/
abbrev up (c : Cst) (R₀ : ℝ) (F : Fam M 0) (h : ℕ → ℝ) (j : ℕ) : Fam M 0 := lifted (h j) (stage c R₀ F j).2

/-- **the bound of one function**; it reads scalar data only -/
def size (c : Cst) (R₀ : ℝ) (F : Fam M 0) (h : ℕ → ℝ) (N : ℕ) (a : (stage c R₀ F N).1.ι) : ℝ :=
  let q := src c R₀ F N a
  c.Rj R₀ q.1 ^ 67 * (liftA (h q.1) ((stage c R₀ F q.1).2.lab q.2.1)).book c.c₀

/-- the scalar books of all stages below N -/
def Books (c : Cst) (R₀ : ℝ) (F : Fam M 0) (h : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ j < N, Book c R₀ j (up c R₀ F h j) (c.lam R₀ j - h j) c.ν

theorem books {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
    {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {C₅ : ℝ} {D : ℕ}
    (S : FH.W13.Scalars mG Ki ok agree c C₅ R₀ D h F N) : Books c R₀ F h N := by
  intro j hj
  have g := geometry S.hM S.hc S.th S.hok (S.st j hj)
  exact ⟨⟨g.gx,g.mass,g.near,g.diam⟩,fun a => mul_nonneg ((S.st j hj).lab a).1.A0 (exp_pos _).le,
    S.site j hj,S.decay j,FH.R6.Rj1 S.hc S.th.h1 j,S.hc.v⟩

/-- the same labels, as pairs of the enlarged families -/
def srcUp (h : ℕ → ℝ) (a : (stage c R₀ F N).1.ι) : Labels (up c R₀ F h) := ⟨(src c R₀ F N a).1,(src c R₀ F N a).2⟩
theorem srcUp_inj : Function.Injective (srcUp (c := c) (R₀ := R₀) (F := F) (N := N) h) := src_inj N

/-- **(H8)** for the potential of stage N -/
theorem size_sum (hc : c.Ok) (B : Books c R₀ F h N) (k i : ℕ) (z : M.Cell) (S : Finset (stage c R₀ F N).1.ι)
    (hL : Large (jetC c.Cv k) (67+9+k) c.ν R₀)
    (hS : ∀ a ∈ S, i ≤ (stage c R₀ F N).1.gen a ∧ z ∈ (stage c R₀ F N).1.sup a) :
    ∑ a ∈ S, (1 + M.diam ((stage c R₀ F N).1.sup a))^k * size c R₀ F h N a ≤
      FH.HR.dlt (jetC c.Cv k) 67 c.ν c.ϱ R₀ i k := by
  let f : Labels (up c R₀ F h) → ℝ := fun q => c.Rj R₀ q.1 ^ 67 * (((up c R₀ F h) q.1).lab q.2.1).book c.c₀
  have H := H8 (F := up c R₀ F h) (l := fun j => c.lam R₀ j - h j) (i := i) (z := z) (by linarith [hc.r.1]) hc.n.1 hc.v hL
    (S.map ⟨srcUp h,srcUp_inj⟩) f ?_ ?_ ?_
  · rw [Finset.sum_map] at H
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) H
    rw [src_sup]; rfl
  · intro j hj
    obtain ⟨q,h1,rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.1 h1
    exact B _ (src_lt a)
  · intro q hq
    obtain ⟨a,h1,rfl⟩ := Finset.mem_map.1 hq
    obtain ⟨h2,h3⟩ := hS a h1
    rw [src_gen] at h2; rw [src_sup] at h3
    exact ⟨h2,h3⟩
  · intro q _
    exact le_of_eq (by simp only [f]; congr 1; exact (rpow_natCast _ 67).symm)

#print axioms src_val
#print axioms books
#print axioms size_sum
end FH.B86T
