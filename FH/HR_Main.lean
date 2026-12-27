/-
FH.HR_Main (second encoding of Parts H, I): the conclusion `I_16 D` of FH.I_Stmt implies Theorem 0.1 exactly as stated in FH.A_Model
(`FH.A.Theorem_0_1`): same Hamiltonian, same filling, same normalisation of the state and of the pair operator.
Hypotheses: `I_16 D` for good local data, and the existence of good local data at the root `r_*` (Lemma A.1).
-/
import FH.HR_Rho

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

section Tv
variable {L : ℕ} [NeZero L]
/-- transport of vectors -/
def tv (b : Finset (Site L × LMode) → ℂ) : Vec (Fock L) := WithLp.toLp 2 fun s => b (cfg.symm s)
def tvi (v : Vec (Fock L)) : Finset (Site L × LMode) → ℂ := fun T => v (cfg T)
lemma tvi_tv (b : Finset (Site L × LMode) → ℂ) : tvi (tv b) = b := by funext T; simp [tvi, tv]
lemma tv_tvi (v : Vec (Fock L)) : tv (tvi v) = v := by ext s; show v (cfg (cfg.symm s)) = v s; rw [Equiv.apply_symm_apply]
lemma act_tv (A : FOp L) (b : Finset (Site L × LMode) → ℂ) : act A (tv b) = tv (tr A *ᵥ b) := by
  ext s; rw [act_apply]
  show _ = ∑ T, A (cfg (cfg.symm s)) (cfg T) * b T
  rw [Equiv.apply_symm_apply, ← Equiv.sum_comp cfg]
  exact Finset.sum_congr rfl fun T _ => by simp [tv]
lemma inner_tv (b c : Finset (Site L × LMode) → ℂ) : (inner ℂ (tv b) (tv c) : ℂ) = star b ⬝ᵥ c := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp cfg]
  exact Finset.sum_congr rfl fun T _ => by simp [tv, RCLike.inner_apply, mul_comm]
lemma cnt_cfg (T : Finset (Site L × LMode)) : cnt nup (cfg T) = FH.A.cnt true T ∧ cnt ndn (cfg T) = FH.A.cnt false T := by
  have h : ∀ b : Bool, ∑ x : Site L, (Finset.univ.filter fun j : ZMod 4 => cfg T x (j, b) = true).card = FH.A.cnt b T := by
    intro b; unfold FH.A.cnt
    have e1 : (T.filter fun m => m.2.2 = b).card = ∑ m : Site L × LMode, if m ∈ T ∧ m.2.2 = b then 1 else 0 := by
      rw [show (T.filter fun m => m.2.2 = b) = Finset.univ.filter (fun m : Site L × LMode => m ∈ T ∧ m.2.2 = b) by ext m; simp, Finset.card_filter]
    refine Eq.trans ?_ e1.symm
    have e2 : ∀ x : Site L, (Finset.univ.filter fun j : ZMod 4 => cfg T x (j, b) = true).card =
        ∑ m : LMode, if ((x, m) : Site L × LMode) ∈ T ∧ m.2 = b then 1 else 0 := by
      intro x
      rw [Finset.card_filter]
      have e3 : (∑ m : LMode, if ((x, m) : Site L × LMode) ∈ T ∧ m.2 = b then 1 else 0) =
          ∑ j : ZMod 4, ∑ c : Bool, if ((x, (j, c)) : Site L × LMode) ∈ T ∧ c = b then 1 else 0 := Fintype.sum_prod_type _
      rw [e3]
      apply Finset.sum_congr rfl; intro j _
      rw [Fintype.sum_bool]; cases b <;> simp [cfg_apply]
    have e4 : (∑ m : Site L × LMode, if m ∈ T ∧ m.2.2 = b then 1 else 0) =
        ∑ x : Site L, ∑ m : LMode, if ((x, m) : Site L × LMode) ∈ T ∧ m.2 = b then 1 else 0 := Fintype.sum_prod_type _
    rw [e4]; apply Finset.sum_congr rfl; intro x _; exact e2 x
  exact ⟨h true, h false⟩
lemma sec_tv (hL : Even L) (b : Finset (Site L × LMode) → ℂ) : Sector L (tv b) ↔ b ∈ FH.A.sector (Site L) (3*L^2/2) (3*L^2/2) := by
  obtain ⟨k, rfl⟩ := hL
  have e : 3 * (k+k)^2 = 2 * (3*(k+k)^2/2) := by
    have : 3 * (k+k)^2 = 2 * (6*k^2) := by ring
    omega
  constructor
  · intro h T hT
    have := h (cfg T) (by show b (cfg.symm (cfg T)) ≠ 0; rwa [Equiv.symm_apply_apply])
    rw [(cnt_cfg T).1, (cnt_cfg T).2] at this
    exact ⟨by omega, by omega⟩
  · intro h s hs
    have := h (cfg.symm s) hs
    have c := cnt_cfg (cfg.symm s)
    rw [Equiv.apply_symm_apply] at c
    rw [c.1, c.2]; exact ⟨by omega, by omega⟩
/-- the ground-space projection of FH.A_Model is `ρ_L` -/
theorem rhoL_of_ground (D : Local) (hL : Even L) (ε : ℝ) {n : ℕ} {b : Fin n → FH.A.Vec (FH.A.Tor L × FH.A.I1)} (h : FH.A.IsGround L D.r ε n b) :
    IsRhoL D L ε (((n:ℂ)⁻¹) • ∑ i, vst (tv (b i))) := by
  obtain ⟨E, hE, hb⟩ := h
  have mem : ∀ (F : ℝ) (c : FH.A.Vec (FH.A.Tor L × FH.A.I1)), c ∈ FH.A.eig (FH.A.Hel L D.r ε) (FH.A.sector (FH.A.Tor L) (3*L^2/2) (3*L^2/2)) F ↔
      Sector L (tv c) ∧ act (Hel D L ε) (tv c) = (F:ℂ) • tv c := by
    intro F c
    have e1 : act (Hel D L ε) (tv c) = tv (FH.A.Hel L D.r ε *ᵥ c) := by rw [act_tv, tr_Hel]
    have e2 : (F:ℂ) • tv c = tv ((F:ℂ) • c) := rfl
    rw [e1, e2]
    constructor
    · rintro ⟨a, b⟩; exact ⟨(sec_tv hL c).mpr a, congrArg tv b⟩
    · rintro ⟨a, b⟩; refine ⟨(sec_tv hL c).mp a, ?_⟩
      have := congrArg tvi b; rwa [tvi_tv, tvi_tv] at this
  -- the two lowest values agree
  obtain ⟨v, v1, v2, v3, v4⟩ := secMin_att hL (Hel_herm D L ε) (Hel_cons (D := D) L ε)
  have hmin : secMin L (Hel D L ε) = E := by
    refine le_antisymm ?_ (hE.2 ⟨tvi v, (mem _ _).mpr (by rw [tv_tvi]; exact ⟨v1, v3⟩), ?_⟩)
    · obtain ⟨⟨c, hc, hc0⟩, -⟩ := hE
      obtain ⟨c1, c2⟩ := (mem _ _).mp hc
      have := v4 _ c1
      have hn : 0 < ‖tv c‖^2 := by
        have : tv c ≠ 0 := fun h0 => hc0 (by have := congrArg tvi h0; rw [tvi_tv] at this; rw [this]; first | done | rfl)
        positivity
      have e : (ev (tv c) (Hel D L ε)).re = E * ‖tv c‖^2 := by
        unfold ev; rw [c2, inner_smul_right, inner_self_eq_norm_sq_to_K]
        have e0 : ((E:ℝ):ℂ) * ((‖tv c‖ : ℝ):ℂ)^2 = ((E * ‖tv c‖^2 : ℝ):ℂ) := by push_cast; rfl
        exact (congrArg Complex.re e0).trans (Complex.ofReal_re _)
      rw [e] at this; exact le_of_mul_le_mul_right this hn
    · intro h0; have := congrArg tv h0; rw [tv_tvi] at this
      rw [this] at v2; have h00 : tv (0 : Finset (Site L × LMode) → ℂ) = 0 := rfl
      rw [h00, norm_zero] at v2; exact zero_ne_one v2
  have ortho : Orthonormal ℂ fun i => tv (b i) := by
    rw [orthonormal_iff_ite]; intro i j; rw [inner_tv]; exact hb.ortho i j
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      obtain ⟨⟨c, hc, hc0⟩, -⟩ := hE
      rw [← hb.span, Set.range_eq_empty, Submodule.span_empty] at hc
      exact hc0 ((Submodule.mem_bot _).mp hc)
    · exact h
  refine ⟨n, fun i => tv (b i), hn, ortho, fun i => ?_, fun v hv => ?_, rfl⟩
  · show Sector L _ ∧ _; rw [hmin]; refine (mem _ _).mp ?_; rw [← hb.span]; exact Submodule.subset_span ⟨i, rfl⟩
  · obtain ⟨a, c⟩ := hv; rw [hmin] at c
    have : tvi v ∈ FH.A.eig (FH.A.Hel L D.r ε) (FH.A.sector (FH.A.Tor L) (3*L^2/2) (3*L^2/2)) E := (mem _ _).mpr (by rw [tv_tvi]; exact ⟨a, c⟩)
    rw [← hb.span] at this
    rw [← tv_tvi v]
    refine Submodule.span_induction (p := fun u _ => tv u ∈ Submodule.span ℂ (Set.range fun i => tv (b i))) ?_ ?_ ?_ ?_ this
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro z x _ hx; exact Submodule.smul_mem _ z hx
lemma ex_vst {n : Type*} [Fintype n] [DecidableEq n] (v : Vec n) (A : Matrix n n ℂ) : ex (vst v) A = inner ℂ v (act A v) := by
  unfold ex; rw [trace_mul_comm, PiLp.inner_apply, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, act_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by unfold vst; ring
lemma expect_eq {n : ℕ} (b : Fin n → FH.A.Vec (FH.A.Tor L × FH.A.I1)) (A : FOp L) :
    FH.A.expect b (tr A) = ex (((n:ℂ)⁻¹) • ∑ i, vst (tv (b i))) A := by
  unfold FH.A.expect
  have : ex (((n:ℂ)⁻¹) • ∑ i, vst (tv (b i))) A = (n:ℂ)⁻¹ * ∑ i, ex (vst (tv (b i))) A := by
    unfold ex; rw [smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum, smul_eq_mul]
  rw [this, div_eq_inv_mul]; congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [ex_vst, act_tv, inner_tv]
end Tv

/-- **Theorem 0.1 (FH.A_Model) from Theorem I.16 (FH.I_Stmt)** -/
theorem Theorem_0_1_of (hA1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r) (h16 : ∀ D : Local, D.Good → I_16 D) : FH.A.Theorem_0_1 := by
  intro r hr
  obtain ⟨D, hD, rfl⟩ := hA1 r hr
  obtain ⟨⟨εs, hεs, h⟩, -⟩ := h16 D hD
  refine ⟨εs, hεs, fun ε h0 h1 => ⟨fun η hη => ?_, fun η hη => ?_⟩⟩
  · obtain ⟨Λ, H⟩ := (h ε h0 h1).1 (0.21 - η) (by linarith)
    refine ⟨Λ, fun L nz hL he n b hb => ?_⟩
    have := H L nz he hL _ (rhoL_of_ground D he ε hb)
    unfold ord1 at this
    rw [← expect_eq, tr_mul, tr_star, tr_sum] at this
    simp only [tr_Dop] at this
    rw [div_eq_inv_mul]; exact this
  · obtain ⟨Λ, H⟩ := (h ε h0 h1).2 (0.09 - η) (by linarith)
    refine ⟨Λ, fun L nz hL he n b hb y => ?_⟩
    have := H L nz he hL _ (rhoL_of_ground D he ε hb) y
    unfold corr at this
    rw [← expect_eq, tr_mul, tr_star, tr_Dop, tr_Dop] at this
    exact this
#print axioms rhoL_of_ground
#print axioms Theorem_0_1_of
end FH.HR
