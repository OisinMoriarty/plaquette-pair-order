import BrGround
import Disconnected
/-! Audit bridge, part 3: ROOT's variational root condition is FH's `IsRoot`; then ROOT itself. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Bridge
open Matrix FH.A FH.AR
open Audit (q Q)
abbrev M2 := Fin 2 × I1

/-! ### dictionary on two plaquettes -/
theorem idx_lt2 (a b : FixedHopping.Mode (Fin 2)) : FixedHopping.idx2 a < FixedHopping.idx2 b ↔ l2.rk a < l2.rk b := by
  obtain ⟨a1,a3,a4⟩ := a; obtain ⟨b1,b3,b4⟩ := b
  have ha : a3.val < 4 := ZMod.val_lt a3
  have hb : b3.val < 4 := ZMod.val_lt b3
  show (a1.val*4+a3.val)*2+(if a4 then 0 else 1) < (b1.val*4+b3.val)*2+(if b4 then 0 else 1) ↔
    16*a1.val+(2*a3.val+if a4 then 0 else 1) < 16*b1.val+(2*b3.val+if b4 then 0 else 1)
  cases a4 <;> cases b4 <;> simp <;> omega
theorem ann_eq2 (m : FixedHopping.Mode (Fin 2)) : (FixedHopping.ann FixedHopping.idx2 m : Matrix _ _ ℂ) = ann l2.rk m := by
  ext A B; unfold FixedHopping.ann ann before; simp only [idx_lt2]; rfl
theorem cre_eq2 (m : FixedHopping.Mode (Fin 2)) : (FixedHopping.cre FixedHopping.idx2 m : Matrix _ _ ℂ) = (ann l2.rk m)ᴴ := by
  unfold FixedHopping.cre; rw [ann_eq2]
theorem plaq_eq2 (x : Fin 2) : (FixedHopping.plaquette FixedHopping.idx2 x : Matrix _ _ ℂ) = hraw l2 x := by
  unfold FixedHopping.plaquette FixedHopping.num hraw nn cc; simp only [ann_eq2, cre_eq2]; rfl
theorem link_eq2 (r : ℝ) : (FixedHopping.linkHop FixedHopping.idx2 r 0 1 : Matrix _ _ ℂ) = WW l2 r 0 1 := by
  have e : WW l2 r 0 1 = - ∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Bool, ((TT r i j : ℝ) : ℂ) • ((cc l2 0 i s)ᴴ * cc l2 1 j s + (cc l2 1 j s)ᴴ * cc l2 0 i s) := by
    unfold WW; rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e]; unfold FixedHopping.linkHop cc; simp only [ann_eq2, cre_eq2]; rfl
def H0 : Op M2 := hraw l2 0 + hraw l2 1
theorem H0_eq : (FixedHopping.pairH0 : Matrix _ _ ℂ) = H0 := by unfold FixedHopping.pairH0 H0; rw [plaq_eq2, plaq_eq2]
theorem H0_herm : H0ᴴ = H0 := by unfold H0; rw [conjTranspose_add, hraw_herm, hraw_herm]
theorem H0_Q (y : Fin 2) : Q y 0 H0 := (Audit.hraw_Q l2 0 y).add (Audit.hraw_Q l2 1 y)

/-! ### the shifted operator `K = h₀ + h₁` -/
def KK (d : Loc) : Op M2 := hh l2 d 0 + hh l2 d 1
theorem nn_diag (x : Fin 2) (j : Fin 4) (s : Bool) : nn l2 x j s = diagonal fun S => if (x, (j, s)) ∈ S then (1:ℂ) else 0 := by
  ext T S; unfold nn cc
  have := cre_mul_apply l2.rk (x, l2.emb (j,s)) (ann l2.rk (x, l2.emb (j,s))) T S
  unfold cre at this; rw [this, diagonal_apply]
  show (if (x,(j,s)) ∈ T then _ else _) = _
  by_cases h : (x, (j, s)) ∈ T
  · rw [if_pos h]; unfold ann
    by_cases e : T = S
    · subst e; rw [if_pos ⟨h, rfl⟩, if_pos rfl, if_pos h, before_erase h]; have em : l2.emb (j, s) = (j, s) := rfl; simp [em, ← mul_pow]
    · rw [if_neg, mul_zero, if_neg e]; rintro ⟨h1, h2⟩; exact e (by rw [← Finset.insert_erase h]; erw [h2]; exact Finset.insert_erase h1)
  · rw [if_neg h]; by_cases e : T = S
    · rw [if_pos e, if_neg h]
    · rw [if_neg e]
theorem q_sum (x : Fin 2) (S : Finset M2) : (q x S : ℂ) = ∑ i : I1, if (x, i) ∈ S then (1:ℂ) else 0 := by
  rw [Finset.sum_boole]; congr 1; unfold q
  refine Finset.card_bij' (fun m _ => m.2) (fun i _ => (x, i)) ?_ ?_ ?_ ?_
  · rintro ⟨a, i⟩ h; obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h; simpa using h1
  · intro i h; simpa using h
  · rintro ⟨a, i⟩ h; obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h; rfl
  · intro i h; rfl
theorem Ntot_diag (x : Fin 2) : Ntot l2 x = diagonal fun S => (q x S : ℂ) := by
  unfold Ntot NN; simp only [nn_diag]
  ext T S; simp only [Matrix.add_apply, Matrix.sum_apply, diagonal_apply]
  by_cases e : T = S
  · subst e; simp only [if_true]; rw [q_sum, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  · simp [e]
theorem K_act (d : Loc) {N : ℕ} {E : ℝ} (hE : E = 2 * d.E2 + d.μat * (N - 4)) {v : Vec M2} (hv : ∀ S, v S ≠ 0 → q 0 S + q 1 S = N) :
    KK d *ᵥ v = H0 *ᵥ v - (E:ℂ) • v := by
  have e : KK d = H0 - (((2 * d.E2 : ℝ):ℂ) • 1 + (d.μat:ℂ) • ((Ntot l2 0 - (2:ℂ)•1) + (Ntot l2 1 - (2:ℂ)•1))) := by
    unfold KK hh H0; push_cast; module
  rw [e, sub_mulVec]; congr 1
  funext S
  rw [Ntot_diag, Ntot_diag, hE]
  simp only [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, mulVec_diagonal, smul_eq_mul]
  by_cases h : v S = 0
  · simp [h]
  · have := congrArg (Nat.cast : ℕ → ℂ) (hv S h); push_cast at this ⊢
    linear_combination (d.μat:ℂ) * v S * this
theorem K_herm (d : Loc) : (KK d)ᴴ = KK d := by
  have h : ∀ x, (hh l2 d x)ᴴ = hh l2 d x := fun x => by
    unfold hh
    have hN : (Ntot l2 x)ᴴ = Ntot l2 x := by rw [Ntot_diag, diagonal_conjTranspose]; congr 1; funext S; simp
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hraw_herm, hN, Complex.star_def, Complex.conj_ofReal, map_ofNat]
  unfold KK; rw [conjTranspose_add, h, h]
theorem K_Q (d : Loc) (y : Fin 2) : Q y 0 (KK d) := by
  have dg : ∀ f : Finset M2 → ℂ, Q y 0 (diagonal f) := fun f T S h => by
    have : T = S := by by_contra hc; exact h (diagonal_apply_ne _ hc)
    subst this; ring
  have h1 : Q y 0 (1 : Op M2) := by rw [← diagonal_one]; exact dg _
  have hN : ∀ x, Q y 0 (Ntot l2 x) := fun x => by rw [Ntot_diag]; exact dg _
  have h : ∀ x, Q y 0 (hh l2 d x) := fun x => by
    unfold hh; exact (((Audit.hraw_Q l2 x y).sub (h1.smul _)).sub (((hN x).sub (h1.smul _)).smul _))
  exact (h 0).add (h 1)

/-! ### facts of Lemma A.1 used: `K ≥ 0`, its kernel -/
section local1
variable {d : Loc}
open FH.HX in
theorem K_facts (hd : d.OK) : (∀ v, 0 ≤ (star v ⬝ᵥ (KK d *ᵥ v)).re) ∧ (∀ a b, KK d *ᵥ two d a b = 0) ∧
    (∀ a b, (star (two d a b) ⬝ᵥ two d a b) = 1) ∧
    ∀ v, KK d *ᵥ v = 0 → ∃ c : Bool → Bool → ℂ, v = ∑ a, ∑ b, c a b • two d a b := by
  obtain ⟨τ', σ, ht, H⟩ := FH.HX.one d hd
  have hO := H 0 0 0 0 0
  set D := mkD d τ' 0 0 0 0 0
  have sq : ∀ a b, sgn2 τ' a b * sgn2 τ' a b = 1 := fun a b => by unfold sgn2; rcases ht with rfl | rfl <;> cases a <;> cases b <;> norm_num
  have inj : ∀ p q : Finset M2 → ℂ, tb p = tb q → p = q := fun p q h => by
    funext S; have := congrFun (congrArg WithLp.ofLp h) (cf2 S)
    have h' : p (cf2.symm (cf2 S)) = q (cf2.symm (cf2 S)) := this
    rwa [Equiv.symm_apply_apply] at h'
  have t2t : ∀ a b, tb (two d a b) = ((sgn2 τ' a b : ℝ):ℂ) • tp (lvv D a) (lvv D b) := fun a b => by
    rw [tb_two, smul_smul, ← Complex.ofReal_mul, sq, Complex.ofReal_one, one_smul]
  have hA : ∀ v : Finset M2 → ℂ, tb (KK d *ᵥ v) = FH.HI.act (A2p D) (tb v) := fun v => by rw [act_tb, t2_A]; rfl
  have ev_e : ∀ v : Finset M2 → ℂ, FH.HI.ev (tb v) (A2p D) = star v ⬝ᵥ (KK d *ᵥ v) := fun v => by unfold FH.HI.ev; rw [← hA, inner_tb]
  have Pt : ∀ w : FH.HI.Vec _, FH.HI.act (P2 D) w = ∑ a : Bool, ∑ b : Bool, (∑ t, ∑ u, ((FH.HR.vv D b t * FH.HR.vv D a u : ℝ):ℂ) * w (fun x => if x then t else u)) • tp (lvv D a) (lvv D b) := fun w => by
    ext s
    have pe : ∀ s t, (FH.HI.kb D.v2 D.v2 + FH.HI.kb D.v4 D.v4) s t = ∑ a : Bool, ((FH.HR.vv D a s * FH.HR.vv D a t : ℝ):ℂ) := fun s t => by
      rw [Fintype.sum_bool]; show ((D.v2 s:ℂ)*D.v2 t) + ((D.v4 s:ℂ)*D.v4 t) = _; push_cast; rw [add_comm]; rfl
    have up : ∀ t u, Function.update (Function.update s true t) false u = fun x => if x then t else u := fun t u => by funext x; cases x <;> simp [Function.update]
    unfold P2 FH.HI.Local.pS
    rw [FH.HI.act_mul, act_emb]; simp only [act_emb]
    have rhs : (∑ a : Bool, ∑ b : Bool, (∑ t, ∑ u, ((FH.HR.vv D b t * FH.HR.vv D a u : ℝ):ℂ) * w (fun x => if x then t else u)) • tp (lvv D a) (lvv D b)) s
        = ∑ a : Bool, ∑ b : Bool, (∑ t, ∑ u, ((FH.HR.vv D b t * FH.HR.vv D a u : ℝ):ℂ) * w (fun x => if x then t else u)) * ((FH.HR.vv D a (s false):ℂ) * (FH.HR.vv D b (s true):ℂ)) := by
      simp only [Fintype.sum_bool]; rfl
    rw [rhs]
    have uf : ∀ t, Function.update s true t false = s false := fun t => by simp [Function.update]
    simp only [pe, uf, Finset.sum_mul, Finset.mul_sum, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    rw [up]; push_cast; ring
  refine ⟨fun v => ?_, fun a b => ?_, fun a b => ?_, fun v hv => ?_⟩
  · rw [← ev_e]; exact le_trans (by positivity) (A_gap hO (tb v))
  · apply inj; rw [hA, t2t, FH.HI.act_vsmul]
    have z : FH.HI.act (A2p D) (tp (lvv D a) (lvv D b)) = 0 := by
      have hx : ∀ x, D.hx FH.HI.Local.o2 x = FH.HI.emb x (hl D) := fun x => hx_emb _ _
      unfold A2p; rw [FH.HI.act_add, hx, hx, act_f, act_t, hl_o hO, hl_o hO]
      ext s; show (0:ℂ) * _ + _ * (0:ℂ) = 0; ring
    rw [z, smul_zero]; rfl
  · rw [← inner_tb, t2t, inner_smul_left, inner_smul_right, inner_tp, inner_o hO, inner_o hO, Complex.conj_ofReal, if_pos rfl, if_pos rfl]
    rw [mul_one, mul_one, ← Complex.ofReal_mul, sq, Complex.ofReal_one]
  · have g := A_gap hO (tb v)
    rw [ev_e, hv, dotProduct_zero, Complex.zero_re] at g
    have n0 : ‖FH.HI.act (1 - P2 D) (tb v)‖ = 0 := by nlinarith [sq_nonneg ‖FH.HI.act (1 - P2 D) (tb v)‖]
    rw [norm_eq_zero, FH.HI.act_sub, FH.HI.act_one, sub_eq_zero, Pt] at n0
    refine ⟨fun a b => (∑ t, ∑ u, ((FH.HR.vv D b t * FH.HR.vv D a u : ℝ):ℂ) * tb v (fun x => if x then t else u)) * ((sgn2 τ' a b : ℝ):ℂ), inj _ _ ?_⟩
    have lin : tb (∑ a : Bool, ∑ b : Bool, ((∑ t, ∑ u, ((FH.HR.vv D b t * FH.HR.vv D a u : ℝ):ℂ) * tb v (fun x => if x then t else u)) * ((sgn2 τ' a b : ℝ):ℂ)) • two d a b)
        = ∑ a : Bool, ∑ b : Bool, ((∑ t, ∑ u, ((FH.HR.vv D b t * FH.HR.vv D a u : ℝ):ℂ) * tb v (fun x => if x then t else u)) * ((sgn2 τ' a b : ℝ):ℂ)) • tb (two d a b) := by
      simp only [Fintype.sum_bool]; rfl
    rw [lin]; refine n0.trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [t2t, smul_smul, mul_assoc, ← Complex.ofReal_mul, sq, Complex.ofReal_one, mul_one]

def Nn (a : Bool) : ℕ := if a then 4 else 2
def En (d : Loc) (a : Bool) : ℝ := if a then d.E4 else d.E2
theorem v_card (hd : d.OK) (a : Bool) (S) (h : d.v a S ≠ 0) : S.card = Nn a := by
  cases a; exacts [hd.mem2.1 S h, hd.mem4.1 S h]
theorem at_card (x : Fin 2) (S : Finset M2) : (at' l2 x S).card = q x S := by
  unfold at' q
  refine Finset.card_bij' (fun m _ => (x, m.2)) (fun m _ => ((), m.2)) ?_ ?_ ?_ ?_
  · intro m h; have := (Finset.mem_filter.1 h).2; exact Finset.mem_filter.2 ⟨this, rfl⟩
  · rintro ⟨a, i⟩ h; obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
  · intro m h; rfl
  · rintro ⟨a, i⟩ h; obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h; rfl
theorem two_q (hd : d.OK) {a b : Bool} {S} (h : two d a b S ≠ 0) : q 0 S = Nn a ∧ q 1 S = Nn b := by
  unfold two at h
  exact ⟨by rw [← at_card]; exact v_card hd _ _ (left_ne_zero_of_mul h), by rw [← at_card]; exact v_card hd _ _ (right_ne_zero_of_mul h)⟩
theorem ch_iff (n m : ℕ) (v : Vec M2) : v ∈ fn (FixedHopping.charge2 n m) ↔ ∀ S, v S ≠ 0 → q 0 S = n ∧ q 1 S = m := by
  show (∀ S, ¬ (q 0 S = n ∧ q 1 S = m) → v S = 0) ↔ _
  exact forall_congr' fun S => by tauto
theorem Nn_inj {a b : Bool} (h : Nn a = Nn b) : a = b := by cases a <;> cases b <;> simp_all [Nn]
/-- the ground space with `(n_a, n_b)` electrons is the line of `|ab⟩` -/
theorem ker_line (hd : d.OK) {a b : Bool} {v : Vec M2} (hv : v ∈ fn (FixedHopping.charge2 (Nn a) (Nn b))) (h : KK d *ᵥ v = 0) : ∃ c : ℂ, v = c • two d a b := by
  obtain ⟨c, hc⟩ := (K_facts hd).2.2.2 v h
  refine ⟨c a b, ?_⟩
  rw [ch_iff] at hv
  funext S
  by_cases hS : q 0 S = Nn a ∧ q 1 S = Nn b
  · rw [hc]; simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · intro b' _ hb; by_contra h0
      exact hb (Nn_inj ((two_q hd (right_ne_zero_of_mul h0)).2.symm.trans hS.2))
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha; apply Finset.sum_eq_zero; intro b' _; by_contra h0
      exact ha (Nn_inj ((two_q hd (right_ne_zero_of_mul h0)).1.symm.trans hS.1))
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h1 : v S = 0 := by by_contra h0; exact hS (hv S h0)
    have h2 : two d a b S = 0 := by by_contra h0; exact hS (two_q hd h0)
    rw [h1, Pi.smul_apply, h2, smul_zero]
theorem Etot (a b : Bool) : En d a + En d b = 2 * d.E2 + d.μat * ((Nn a + Nn b : ℕ) - 4) := by
  cases a <;> cases b <;> simp [En, Nn, Loc.μat] <;> ring
theorem two_eig (hd : d.OK) (a b : Bool) : two d a b ∈ eig H0 (fn (FixedHopping.charge2 (Nn a) (Nn b))) (En d a + En d b) := by
  refine ⟨(ch_iff ..).2 fun S h => two_q hd h, ?_⟩
  have := K_act d (Etot a b) (v := two d a b) fun S h => by rw [(two_q hd h).1, (two_q hd h).2]
  rw [(K_facts hd).2.1] at this; exact (sub_eq_zero.1 this.symm)
theorem two_ne (hd : d.OK) (a b : Bool) : two d a b ≠ 0 := fun h => by
  have := (K_facts hd).2.2.1 a b; rw [h] at this; simp at this
theorem low2 (hd : d.OK) (a b : Bool) : Lowest H0 (fn (FixedHopping.charge2 (Nn a) (Nn b))) (En d a + En d b) := by
  refine ⟨⟨_, two_eig hd a b, two_ne hd a b⟩, ?_⟩
  rintro E ⟨v, ⟨hv, hE⟩, h0⟩
  have k := K_act d (Etot a b) (v := v) fun S h => by obtain ⟨h1, h2⟩ := (ch_iff ..).1 hv S h; rw [h1, h2]
  have p := (K_facts hd).1 v
  rw [k, hE, dotProduct_sub, dotProduct_smul, dotProduct_smul, Complex.sub_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← nrm_sq] at p
  have : nrm v ≠ 0 := fun h => h0 (nrm_eq_zero h)
  have : 0 < nrm v ^ 2 := by positivity
  nlinarith
theorem fl2 (hd : d.OK) (a b : Bool) : FixedHopping.floor FixedHopping.pairH0 (FixedHopping.charge2 (Nn a) (Nn b)) = En d a + En d b := by
  rw [H0_eq]
  refine floor_eq H0_herm (fun v hv => ?_) (low2 hd a b)
  rw [ch_iff] at hv ⊢; intro T hT
  simp only [mulVec, dotProduct] at hT
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  have h1 := hv S (right_ne_zero_of_mul hS)
  have h2 := H0_Q 0 T S (left_ne_zero_of_mul hS); have h3 := H0_Q 1 T S (left_ne_zero_of_mul hS)
  exact ⟨by omega, by omega⟩

/-! ### one electron transferred -/
def Tr (n m : ℕ) (S : Finset M2) : Prop := (q 0 S = n+1 ∧ q 1 S = m-1) ∨ (q 0 S = n-1 ∧ q 1 S = m+1)
theorem sup_iff (n m : ℕ) (φ : FixedHopping.Fock M2) : φ ∈ FixedHopping.charge2 (n+1) (m-1) ⊔ FixedHopping.charge2 (n-1) (m+1) ↔ ∀ S, φ S ≠ 0 → Tr n m S := by
  classical
  constructor
  · intro h S hS
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    by_cases h1 : y S = 0
    · have h2 : z S ≠ 0 := fun h2 => hS (by show y S + z S = 0; rw [h1, h2, add_zero])
      exact Or.inr ((ch_iff _ _ (WithLp.ofLp z)).1 hz S h2)
    · exact Or.inl ((ch_iff _ _ (WithLp.ofLp y)).1 hy S h1)
  · intro h
    refine Submodule.mem_sup.2 ⟨WithLp.toLp 2 fun S => if q 0 S = n+1 ∧ q 1 S = m-1 then φ S else 0, ?_, WithLp.toLp 2 fun S => if q 0 S = n+1 ∧ q 1 S = m-1 then 0 else φ S, ?_, ?_⟩
    · exact (ch_iff _ _ _).2 fun S hS => by by_contra hc; exact hS (if_neg hc)
    · refine (ch_iff _ _ _).2 fun S hS => ?_
      by_cases hc : q 0 S = n+1 ∧ q 1 S = m-1
      · exact absurd (if_pos hc) hS
      · have : φ S ≠ 0 := fun h0 => hS (by show (if _ then _ else _) = _; rw [if_neg hc, h0])
        exact (h S this).resolve_left hc
    · ext S; show (if _ then _ else _) + (if _ then _ else _) = φ S; split_ifs <;> simp
theorem W_tr (r : ℝ) {T S : Finset M2} (h : WW l2 r 0 1 T S ≠ 0) :
    ((q 0 T : ℤ) = q 0 S + 1 ∧ (q 1 T : ℤ) = q 1 S - 1) ∨ ((q 0 T : ℤ) = q 0 S - 1 ∧ (q 1 T : ℤ) = q 1 S + 1) := by
  have hop : ∀ (x y : Fin 2) (i j : Fin 4) (s : Bool) (z : Fin 2), Q z (-(if x = z then -1 else 0) + (if y = z then -1 else 0)) ((cc l2 x i s)ᴴ * cc l2 y j s) := fun x y i j s z =>
    (Audit.ann_Q l2.rk (x, l2.emb (i,s)) z).star.mul (Audit.ann_Q l2.rk (y, l2.emb (j,s)) z)
  unfold WW at h; rw [neg_apply, neg_ne_zero, Matrix.sum_apply] at h
  obtain ⟨s, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h; rw [Matrix.sum_apply] at h
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h; rw [Matrix.sum_apply] at h
  obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.add_apply] at h
  have h := right_ne_zero_of_smul h
  by_cases h1 : ((cc l2 0 i s)ᴴ * cc l2 1 j s) T S = 0
  · rw [h1, zero_add] at h
    have a := hop 1 0 j i s 0 T S h; have b := hop 1 0 j i s 1 T S h; norm_num at a b; right; constructor <;> omega
  · have a := hop 0 1 i j s 0 T S h1; have b := hop 0 1 i j s 1 T S h1; norm_num at a b; left; constructor <;> omega

/-- **ROOT's variational second-order energy is FH's resolvent value.** -/
theorem second_eq (hd : d.OK) {r v : ℝ} {a b : Bool} (h : SecOrd d r a b a b v) : FixedHopping.secondOrder r (Nn a) (Nn b) = v := by
  classical
  obtain ⟨z, hz, hv⟩ := h
  change KK d *ᵥ z = _ at hz
  obtain ⟨pos, -, unit, -⟩ := K_facts hd
  set t := two d a b with ht
  set w := WW l2 r 0 1 *ᵥ t with hw
  have na : 1 ≤ Nn a := by cases a <;> simp [Nn]
  have nb : 1 ≤ Nn b := by cases b <;> simp [Nn]
  have wt : ∀ T, w T ≠ 0 → Tr (Nn a) (Nn b) T := fun T hT => by
    rw [hw] at hT; simp only [mulVec, dotProduct] at hT
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    obtain ⟨h1, h2⟩ := two_q hd (right_ne_zero_of_mul hS)
    rcases W_tr r (left_ne_zero_of_mul hS) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; constructor <;> omega
    · right; constructor <;> omega
  have tot : ∀ T, Tr (Nn a) (Nn b) T → q 0 T + q 1 T = Nn a + Nn b := fun T h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hsym : ∀ x y : Vec M2, (star x ⬝ᵥ (KK d *ᵥ y)).re = (star y ⬝ᵥ (KK d *ᵥ x)).re := fun x y => by
    have : star x ⬝ᵥ (KK d *ᵥ y) = star (star y ⬝ᵥ (KK d *ᵥ x)) := by rw [star_dotProduct, adj_dot, K_herm]
    rw [this]; exact Complex.conj_re _
  have flip : ∀ x y : Vec M2, (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := fun x y => by
    rw [show star x ⬝ᵥ y = star (star y ⬝ᵥ x) by rw [star_dotProduct]]; exact Complex.conj_re _
  have vre : (star w ⬝ᵥ z).re = -v := by
    have := congrArg Complex.re hv; rw [Complex.neg_re, Complex.ofReal_re] at this; linarith
  -- the value as a function of `φ`
  have val : ∀ (ψ φ : FixedHopping.Fock M2) (c : ℂ), WithLp.ofLp ψ = c • t → (∀ S, φ S ≠ 0 → Tr (Nn a) (Nn b) S) →
      (FixedHopping.sand φ FixedHopping.pairH0 φ).re - FixedHopping.floor FixedHopping.pairH0 (FixedHopping.charge2 (Nn a) (Nn b)) * ‖φ‖^2
        + 2 * (FixedHopping.sand φ (FixedHopping.linkHop FixedHopping.idx2 r 0 1) ψ).re
      = (star (WithLp.ofLp φ) ⬝ᵥ (KK d *ᵥ WithLp.ofLp φ)).re + 2 * (star (WithLp.ofLp φ) ⬝ᵥ (c • w)).re := fun ψ φ c hψ hφ => by
    rw [fl2 hd, sand_eq, sand_eq, H0_eq, link_eq2, hψ, mulVec_smul, K_act d (Etot a b) (v := WithLp.ofLp φ) fun S h => tot S (hφ S h),
      dotProduct_sub, dotProduct_smul _ _ (WithLp.ofLp φ), Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ← nrm_sq, nrm_of]
  have gm : ∀ ψ : FixedHopping.Fock M2, ψ ∈ FixedHopping.groundSpace FixedHopping.pairH0 (FixedHopping.charge2 (Nn a) (Nn b)) ↔
      WithLp.ofLp ψ ∈ eig H0 (fn (FixedHopping.charge2 (Nn a) (Nn b))) (En d a + En d b) := fun ψ => by
    rw [← ground_eq (H := H0) (by rw [← H0_eq]; exact fl2 hd a b), ← H0_eq]; exact Iff.rfl
  have t1 : nrm t ^ 2 = 1 := by rw [nrm_sq, unit]; rfl
  unfold FixedHopping.secondOrder
  refine IsLeast.csInf_eq ⟨⟨WithLp.toLp 2 t, (gm _).2 (two_eig hd a b), ?_, WithLp.toLp 2 fun S => if Tr (Nn a) (Nn b) S then -z S else 0, (sup_iff ..).2 fun S hS => ?_, ?_⟩, ?_⟩
  · show nrm t = 1; nlinarith [nrm_nonneg t]
  · by_contra hc; exact hS (if_neg hc)
  · refine Eq.trans ?_ (val (WithLp.toLp 2 t) (WithLp.toLp 2 fun S => if Tr (Nn a) (Nn b) S then -z S else 0) 1 (one_smul _ _).symm fun S hS => by by_contra hc; exact hS (if_neg hc)).symm
    show v = (star (fun S => if Tr (Nn a) (Nn b) S then -z S else 0) ⬝ᵥ (KK d *ᵥ fun S => if Tr (Nn a) (Nn b) S then -z S else 0)).re + 2 * (star (fun S => if Tr (Nn a) (Nn b) S then -z S else 0) ⬝ᵥ ((1:ℂ) • w)).re
    set p : Vec M2 := fun S => if Tr (Nn a) (Nn b) S then -z S else 0 with hp
    have e1 : KK d *ᵥ p = -w := by
      funext T
      have : (KK d *ᵥ p) T = if Tr (Nn a) (Nn b) T then -(KK d *ᵥ z) T else 0 := by
        simp only [mulVec, dotProduct, hp]
        have key : ∀ S, KK d T S * (if Tr (Nn a) (Nn b) S then -z S else 0) = if Tr (Nn a) (Nn b) T then -(KK d T S * z S) else 0 := fun S => by
          by_cases h : KK d T S = 0
          · simp [h]
          · have h2 := K_Q d 0 T S h; have h3 := K_Q d 1 T S h
            have : Tr (Nn a) (Nn b) S ↔ Tr (Nn a) (Nn b) T := by unfold Tr; rw [show q 0 T = q 0 S by omega, show q 1 T = q 1 S by omega]
            simp only [this]; split_ifs <;> ring
        simp only [key]; split_ifs
        · rw [Finset.sum_neg_distrib]
        · simp
      rw [this, hz]; split_ifs with h
      · rfl
      · have : w T = 0 := by by_contra h0; exact h (wt T h0)
        simp [this]
    have e2 : (star p ⬝ᵥ w).re = v := by
      rw [flip]
      have : star w ⬝ᵥ p = -(star w ⬝ᵥ z) := by
        simp only [dotProduct, hp, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs with h
        · ring
        · have : w S = 0 := by by_contra h0; exact h (wt S h0)
          simp [this]
      rw [this, Complex.neg_re, vre, neg_neg]
    rw [e1, one_smul, dotProduct_neg, Complex.neg_re, e2]; ring
  · rintro x ⟨ψ, hψ, hn, φ, hφ, rfl⟩
    rw [gm] at hψ
    have k0 : KK d *ᵥ WithLp.ofLp ψ = 0 := by
      rw [K_act d (Etot a b) (v := WithLp.ofLp ψ) fun S h => by obtain ⟨h1, h2⟩ := (ch_iff ..).1 hψ.1 S h; rw [h1, h2], hψ.2, sub_self]
    obtain ⟨c, hc⟩ := ker_line hd hψ.1 k0
    have c1 : ‖c‖^2 = 1 := by
      have : nrm (WithLp.ofLp ψ) = 1 := hn
      rw [hc, nrm_smul] at this
      calc ‖c‖^2 = ‖c‖^2 * nrm t^2 := by rw [t1, mul_one]
        _ = 1 := by rw [← mul_pow, this, one_pow]
    rw [val ψ φ c hc ((sup_iff ..).1 hφ)]
    set f : Vec M2 := WithLp.ofLp φ
    have kw : KK d *ᵥ (c • z) = c • w := by rw [mulVec_smul, hz]
    have g := pos (f + c • z)
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re, Complex.add_re, hsym (c • z) f, kw] at g
    have l : (star (c • z) ⬝ᵥ (c • w)).re = -v := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
      have : star c * c = ((‖c‖^2 : ℝ):ℂ) := by rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [this, c1, Complex.ofReal_one, one_smul, flip, vre]
    rw [l] at g; linarith

theorem density_eq (hd : d.OK) {r V : ℝ} (h : IsV d r V) : FixedHopping.densityCoupling r = V := by
  obtain ⟨v22, v44, v24, v42, h1, h2, h3, h4, rfl⟩ := h
  have n2 : Nn false = 2 := rfl
  have n4 : Nn true = 4 := rfl
  have e1 := second_eq (a := false) (b := false) hd h1
  have e2 := second_eq (a := true) (b := true) hd h2
  have e3 := second_eq (a := false) (b := true) hd h3
  have e4 := second_eq (a := true) (b := false) hd h4
  rw [n2] at e1; rw [n4] at e2; rw [n2, n4] at e3 e4
  unfold FixedHopping.densityCoupling; rw [e1, e2, e3, e4]
end local1

/-- **the two root conditions are equivalent** -/
theorem root_iff (r : ℝ) : FixedHopping.IsRoot r ↔ IsRoot r := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d, hd, -, -, -, -, -, -, ⟨a, b, c, hV⟩, -⟩ := FH.HX.A_1_proof
    have := density_eq hd (hV r); rw [h3] at this
    exact ⟨h1, h2, d, hd, by rw [this]; exact hV r⟩
  · rintro ⟨h1, h2, d, hd, h⟩; exact ⟨h1, h2, density_eq hd h⟩

/-- **The frozen ROOT, derived from `FH.Main.final`.** -/
theorem ROOT_holds : FixedHopping.ROOT := by
  obtain ⟨⟨r, hr, -⟩, -, T⟩ := FH.Main.final
  refine ⟨⟨r, (root_iff r).2 hr⟩, fun r hr => ?_⟩
  obtain ⟨e, he, h⟩ := T r ((root_iff r).1 hr)
  exact ⟨e, he, fun ε h0 h1 => order_of (h ε h0 h1).1 (h ε h0 h1).2⟩
theorem TARGET_holds : FixedHopping.TARGET := FixedHopping.target_of_root ROOT_holds
#print axioms root_iff
#print axioms ROOT_holds
#print axioms TARGET_holds
end Bridge
