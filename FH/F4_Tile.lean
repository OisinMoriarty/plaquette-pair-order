/-
The ground energy per site of the pure square torus does not exceed that
of an open rectangle tiling it in at least two copies along each axis.
Use a product vector in one charge sector. No boundary loss is required.
-/
import FH.F4_Bare
import FH.HX_TZM
import FH.HX_RE
open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace FH.F4
open FH.HI FH.HR FH.HX FH.HX.Pm

/-- A charge eigenvector at the ground energy, by projection onto one nonzero sector. -/
theorem sector_min {V : Type} [Fintype V] [DecidableEq V] (nb : V → Bool → Option V) :
    ∃ (ψ : Vec (V → Bool)) (y : ℝ), ‖ψ‖ = 1 ∧ act (nG V) ψ = (y:ℂ) • ψ ∧
      (ev ψ (HN nb)).re = gs (HN nb) := by
  obtain ⟨v, nv, hv⟩ := low_vec (HN_h nb)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    have zv : v = 0 := by ext i; exact h i
    simp [zv] at nv
  let y := oc i
  let w : Vec (V → Bool) := WithLp.toLp 2 fun s => if oc s = y then v s else 0
  have w0 : w ≠ 0 := by
    intro h
    have a := congrArg (fun z : Vec (V → Bool) => z i) h
    exact hi (by simpa [w, y] using a)
  have hn : act (nG V) w = (y:ℂ) • w := by
    rw [nG_diag]; ext t; rw [act_apply, Finset.sum_eq_single t (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
    change _ * (if oc t = y then v t else 0) = (y:ℂ) * (if oc t = y then v t else 0)
    by_cases k : oc t = y
    · rw [if_pos k, k]
    · rw [if_neg k, mul_zero, mul_zero]
  have off : ∀ s t, oc s ≠ oc t → HN nb s t = 0 := fun s t h => by
    have k := congrFun (congrFun (HN_nG nb) s) t
    rw [nG_diag, diagonal_mul, mul_diagonal] at k
    have : (((oc s : ℝ):ℂ) - ((oc t : ℝ):ℂ)) * HN nb s t = 0 := by linear_combination k
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun e => h (Complex.ofReal_injective e))
  have hw : act (HN nb) w = (gs (HN nb) : ℂ) • w := by
    ext s
    have e := congrArg (fun z : Vec (V → Bool) => z s) hv
    change act (HN nb) v s = (gs (HN nb) : ℂ) * v s at e
    rw [act_apply] at e ⊢
    change _ = (gs (HN nb) : ℂ) * (if oc s = y then v s else 0)
    by_cases h : oc s = y
    · rw [if_pos h, ← e]; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases k : oc t = y
      · change _ * (if oc t = y then v t else 0) = _; rw [if_pos k]
      · rw [off s t (by rw [h]; exact Ne.symm k), zero_mul, zero_mul]
    · rw [if_neg h, mul_zero]; apply Finset.sum_eq_zero; intro t _
      by_cases k : oc t = y
      · rw [off s t (by rw [k]; exact h), zero_mul]
      · change _ * (if oc t = y then v t else 0) = _; rw [if_neg k, mul_zero]
  let ψ := ((‖w‖⁻¹ : ℝ):ℂ) • w
  have wp := norm_pos_iff.mpr w0
  have hψ : ‖ψ‖ = 1 := by
    unfold ψ; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr wp.le), inv_mul_cancel₀ wp.ne']
  have gψ : act (HN nb) ψ = (gs (HN nb) : ℂ) • ψ := by
    unfold ψ; rw [act_vsmul, hw, smul_comm]
  refine ⟨ψ, y, hψ, by unfold ψ; rw [act_vsmul, hn, smul_comm], ?_⟩
  unfold ev; rw [gψ, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp

/-- Charge-sector product trial on a tiled graph, in the notation of G.4. -/
theorem tile_upper {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
    {nbV : V → Bool → Option V} {nbB : T × V → Bool → Option (T × V)} (h : Tiled nbV nbB) :
    gs (HN nbB) ≤ (Fintype.card T : ℝ) * gs (HN nbV) := by
  obtain ⟨ψ, y, h1, hy, e⟩ := sector_min nbV
  let Φ := mb (Tb V T) (pvc fun _ : T => ψ)
  have hΦ : ‖Φ‖ = 1 := by rw [← mv_norm (Tb V T)]; unfold Φ; rw [mv_mb, pvc_n h1]
  have b := gs_le (HN nbB) Φ hΦ
  rw [HB_eq h, gs_sub, mv_ev] at b
  unfold Φ at b
  rw [mv_mb, HB_pvc h h1 hy, show ((Fintype.card T : ℕ):ℂ) = ((Fintype.card T : ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, e] at b
  rw [HB_eq h, gs_sub]; exact b

-- Reindex the links as in SB_tor.
theorem tor_gs {L : ℕ} [NeZero L] (h2 : 2 ≤ L) : gs (HN (FHG.tor L).nb) = EX L := by
  let nh : HI.Site L → Bool → Option (HI.Site L) := fun x j => some (x + e1 L (!j))
  have hH : HN nh = HX L := by
    unfold HN HX Exch; rw [neg_smul]; congr 2
    rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (HI.Site L)) (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))]
    refine Finset.sum_congr rfl fun p _ => ?_
    show Pm.XX p.1 (p.1 + e1 L (!!p.2)) = _; rw [Bool.not_not]; rfl
  have e : (FHG.tor L).nb = pb (FH.HX.vE L).symm nh := by
    funext y j; obtain ⟨x, rfl⟩ := (FH.HX.vE L).surjective y
    show _ = Option.map _ (nh ((FH.HX.vE L).symm (FH.HX.vE L x)) j); rw [Equiv.symm_apply_apply]
    have := nb_vE h2 x (!j); rw [Bool.not_not] at this; exact this
  rw [e, HN_pb, gs_sub, hH]; rfl

theorem tor_tile {A a B b L : ℕ} [NeZero L] (h : A * a = L) (h' : B * b = L) (hA : 2 ≤ A) (hB : 2 ≤ B) (h2 : 2 ≤ L) :
    EX L ≤ (A:ℝ) * B * FHG.minE (Hr (oS a b)) := by
  have u := tile_upper (tiled_open h h' hA hB)
  rw [HN_pb, gs_sub, tor_gs h2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at u
  rw [minE_gs (Hr_T _), cx_Hr]
  exact u
end FH.F4
#print axioms FH.F4.tor_tile
