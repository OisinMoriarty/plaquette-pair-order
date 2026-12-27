import FH.R6_In5
import FH.CN_OutB
open FH.C FH.PA FH.PB FH.HI FH.R6 FH.AR FH.PC FH.PC.A8
open scoped ENNReal
noncomputable section
namespace FH.B86S

/-- Deterministic preliminary allowance, with the original indices,
probability measures, marks and coefficients. -/
def envelope {M : PM} {g : ℝ} (F : Fam M g) (a : ℝ) : Fam M g :=
  ⟨F.ι, fun i => {F.lab i with A := Real.exp (-(a * (F.lab i).m))}⟩

theorem same_law {M : PM} {g : ℝ} (F : Fam M g) (a : ℝ) (i : F.ι) :
    ((envelope F a).lab i).π = (F.lab i).π ∧
    ((envelope F a).lab i).f = (F.lab i).f ∧
    ((envelope F a).lab i).marks = (F.lab i).marks := ⟨rfl,rfl,rfl⟩

variable {D : Local} (b : SBas D)
set_option maxHeartbeats 1000000 in
theorem count (c : Cst) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (g a t : ℝ) (h : t + Real.log 38 ≤ a) :
    BLe c (envelope (famC (F0B b ε P hor d J c.κ g)) a) t 1 := by
  classical
  intro z T hT
  let Γ : Finset (Sl d × Fin J) → ℝ := fun Z => Real.exp (-(a * Z.card))
  change Finset (F0B b ε P hor d J c.κ g).ι at T
  let F := envelope (famC (F0B b ε P hor d J c.κ g)) a
  have tr : ∑ i ∈ T, (F.lab i).book c.c₀ * Real.exp (t * (F.lab i).m) =
      ∑ Z ∈ T.image Subtype.val, Γ Z * Real.exp (t * Z.card) := by
    rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext e]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : (F.lab i).fsum = 0 := by unfold Label.fsum; exact Finset.sum_of_isEmpty (ι := Empty) _
    unfold Label.book; rw [hf, mul_zero, neg_zero, Real.exp_zero, mul_one]; rfl
  refine tr.le.trans ?_
  obtain ⟨p, o⟩ := z
  have mem : ∀ Z ∈ T.image Subtype.val, FH.A.Hist.CConn (cadj (nbS d) J true) Z ∧ (((p, o) : RC d J) ∈ SZr d J Z) := fun Z hZ => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hZ; exact ⟨i.2.2.1, hT i hi⟩
  refine FH.A.Hist.A_10_3 (cadj (nbS d) J true) (count_cells d J) Γ (fun _ => le_rfl) h p
    (match o with | none => p | some k => nxt p k) _ fun Z hZ => ⟨(mem Z hZ).1, ?_⟩
  have m := (mem Z hZ).2
  unfold SZr at m; rw [Finset.mem_filter] at m
  cases o with
  | none => exact Or.inl m.2
  | some k => exact m.2

theorem initial (hD : D.Good) (c : Cst) (hc : c.Ok) (B m₀ : ℝ) (hm : 0 ≤ m₀) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
      ∀ ε, 0 < ε → ε ≤ Real.exp (-R₀) → ∀ P : Params, |P.τ * P.μ| ≤ m₀ →
      ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d → ∀ g : ℝ,
      let F := famC (F0B b ε P hor d J c.κ g)
      (∀ i, (F.lab i).A ≤ ((envelope F (R₀/12)).lab i).A) ∧
      BLe c (envelope F (R₀/12)) (c.lam R₀ 0 + B) 1 ∧ BLe c F (c.lam R₀ 0 + B) 1 := by
  obtain ⟨cc, hc0, h⟩ := GZ_exp hD b
  obtain ⟨R₁, h1, he⟩ := eth c hc 12 (12*(B + Real.log 38))
  refine ⟨max R₁ (2*(66*c.κ + Real.log ((1+m₀)/cc))), h1.trans (le_max_left _ _),
    fun R₀ hR ε e0 e P hP hor d J _ _ ed d4 g => ?_⟩
  obtain ⟨hr, hr'⟩ := max_le_iff.mp hR
  have hr0 := h1.trans hr
  have hε : ε ≤ cc * Real.exp (-(6*(R₀/12) + 66*c.κ)) / (1+m₀) := by
    refine e.trans ?_
    have x : 0 < (1+m₀)/cc := by positivity
    calc Real.exp (-R₀) ≤ Real.exp (-(6*(R₀/12) + 66*c.κ) - Real.log ((1+m₀)/cc)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log x]; field_simp
  have hz := h c.κ (R₀/12) m₀ (by linarith [hc.k, le_max_right c.Ccl 0]) (by linarith)
    hm ε e0 hε P hP hor d J ed d4
  let F := famC (F0B b ε P hor d J c.κ g)
  have ub : ∀ i, (F.lab i).A ≤ ((envelope F (R₀/12)).lab i).A :=
    fun i => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hz i.1 i.2.1)
  have co := count b c ε P hor d J g (R₀/12) (c.lam R₀ 0 + B) (by linarith [he R₀ hr])
  refine ⟨ub, co, fun z T hT => le_trans ?_ (co z T hT)⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ub i) (Real.exp_pos _).le) (Real.exp_pos _).le
end FH.B86S
#print axioms FH.B86S.same_law
#print axioms FH.B86S.count
#print axioms FH.B86S.initial
