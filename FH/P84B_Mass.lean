/-
The moment bound (B27) on the torus. The free rate is raised once so that it
dominates the amplitudes, the tilt and the skew; the seam is the time zero of
the clock list. Old flags are dropped, at most their rewards are paid.
-/
import FH.P84B_Quiet
import FH.P84T_Short
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.HX.Sh hiding tmE
open FH.P84A FH.BP
open FHG (tvol)
variable {P : Params} {d J n : ℕ} {g q l A : ℝ} {y : FHG.Fld} {Φ : FHG.MPot} {G : FHG.Graph}
  {T : List ℝ} {N : Set ℝ}

def boost (τ : ℝ) := 8*τ*Real.exp 3
def hot (P : Params) : Params :=
  { P with τ := boost P.τ, hτ := by have := P.hτ; unfold boost; positivity }

/-- the torus with one more row, which holds every move across the seam -/
def pad (d J : ℕ) : Box := { FHG.tbox d J with L1 := d+1, L2 := d+1 }

theorem pad_ok {ev : FreeEvent} (h : FHG.okT d ev) : ev.ok (pad d J).sites := by
  have up {x : Site} (m : x ∈ (FHG.tbox d 1).sites) : x ∈ (pad d J).sites ∧
      ∀ b, nbr x b ∈ (pad d J).sites := by
    rw [R4.mem_bx] at m
    refine ⟨?_,fun b => ?_⟩
    · rw [mem_s]; simp only [pad,FHG.tbox]; push_cast; omega
    · rw [mem_s]; cases b <;> simp [pad,FHG.tbox,nbr] <;> omega
  cases ev with
  | pin x a b => exact ⟨(up h.1).1,h.2⟩
  | move x o a b a' b' => exact ⟨(up h.1).1,(up h.1).2 o,h.2⟩

theorem rate_ge (P : Params) {ev : FreeEvent} (h : FHG.okT d ev) :
    4*|P.τ| * Real.exp 3 ≤ B.okRate (hot P) 0 (pad d J) ev := by
  have t := P.hτ
  have e := Real.exp_pos 3
  have z : B.n3 0 = 0 := by simp [B.n3]
  unfold B.okRate
  rw [if_pos (pad_ok h),abs_of_pos t]
  have r2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have p : 0 < P.τ*Real.exp 3 := by positivity
  cases ev with
  | move => simp only [B.rate,hot,boost]; rw [z,Real.exp_zero]; linarith
  | pin => simp only [B.rate,hot,boost]; nlinarith

theorem weight_rates (h : Range P g y Φ d J) (w : Word) (t : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    FHG.weightT P g y Φ ⟨d,J,w,G,⟨n,t,ev⟩⟩ ≤
      E (baseCost P.τ*tvol d J) * rates (hot P) 0 (pad d J) ev := by
  by_cases k : ∀ i, FHG.okT d (ev i)
  · refine (h.weight t ev).trans ?_
    unfold E rates
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    calc (4*|P.τ| * Real.exp 3)^n = ∏ _i : Fin n, 4*|P.τ| * Real.exp 3 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => rate_ge P (k i)
  · unfold FHG.weightT
    rw [if_neg fun z => k z.1]
    exact zero_le _

theorem fold_edge (F : Fold d J G) (hy : y.nm ≤ 1/4) : |FHG.edgeXT G y.vec| ≤ (G.E:ℝ) := by
  unfold FHG.edgeXT
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (1:ℝ)) fun i _ => ?_).trans_eq (by simp))
  dsimp only
  obtain ⟨a,b,c⟩ := FHG.Anchor.step_size (F.kind i)
  rw [abs_sub_comm] at a b c
  have p (j : Fin 3) {r : ℝ} (h : |r| ≤ 1) : |r * y.vec j| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul h ((BR.abs_le_n3 _ _).trans ((FH.RiskT.vec_bd y).trans hy))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have m : |((G.edge i).ne:ℝ)| ≤ 1 := by
    rcases F.lab i with e|e|e <;> norm_num [e]
  rw [abs_mul]
  refine (mul_le_mul m ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (p 0 (by exact_mod_cast a)) (p 1 (by exact_mod_cast b))))
    (p 2 c))) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem damp (hd : 0 < d) : 16*B.totRate (hot P) 0 (pad d J) ≤ speed (boost P.τ)*(d:ℝ)^2 := by
  have t : 0 < boost P.τ := (hot P).hτ
  have a := BR.totRate_le (hot P) (b:=0) (by simp [B.n3]) (pad d J)
  have e : (((pad d J).L1:ℝ)*(pad d J).L2) = ((d:ℝ)+1)^2 := by simp [pad]; ring
  rw [e] at a
  change _ ≤ 1056*boost P.τ*_ at a
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have b : ((d:ℝ)+1)^2 ≤ 4*(d:ℝ)^2 := by nlinarith
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ 1056*boost P.τ by positivity)
  unfold speed
  nlinarith [sq_nonneg (d:ℝ)]

/-- (B27) with the failure exponent already inserted -/
theorem moment (h : Range P g y Φ d J) (F : Fold d J G) (hN : N.Countable) (hq : 0 < q)
    (small : (2+4*T.length)*q*(speed (boost P.τ)*(d:ℝ)^2) ≤ 1)
    (f : FHG.THist → ℝ≥0∞) (f1 : ∀ a, f a ≤ 1)
    (light : ∀ (i : PA.KT d) (n : ℕ) (t : Fin n → ℝ) (ev : Fin n → FreeEvent),
      t ∈ simplex (FHG.tbox d J) n → (∀ z, t z ∉ N) →
      FHG.weightT P g y Φ (path d J G i (lst t ev)) ≠ 0 →
      G.E + bill q 0 T t ≤ A → f (path d J G i (lst t ev)) ≤ E (-A)) :
    FHG.ZT P g y Φ d J G f ≤
      E (2*G.E + (baseCost P.τ+speed (boost P.τ)+3)*tvol d J - A) := by
  have t0 : (FHG.tbox d J).t0 = 0 := rfl
  have len : (pad d J).len = J := by simp [pad,FHG.tbox,h.hj]
  have lp : 0 < speed (boost P.τ)*(d:ℝ)^2 := by
    have := speed_pos (hot P).hτ
    have : (0:ℝ) < d := by exact_mod_cast h.hd
    change 0 < speed (boost P.τ) at *
    positivity
  have core (i : PA.KT d) : (∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ t in simplex (FHG.tbox d J) n, FHG.weightT P g y Φ ⟨d,J,FHG.perW i,G,⟨n,t,ev⟩⟩ *
        f ⟨d,J,FHG.perW i,G,⟨n,t,ev⟩⟩) ≤
      E (baseCost P.τ*tvol d J + G.E - A) * E (speed (boost P.τ)*(d:ℝ)^2*J+1) := by
    have u := unmarked (P:=hot P) (Q:=pad d J) (b:=0) hq lp small (damp h.hd)
    rw [len] at u
    refine le_trans ?_ (mul_le_mul_left' u _)
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_const_mul' _ _ (E_ne _)]
    change _ ≤ ∫⁻ t in simplex (FHG.tbox d J) n, _
    refine lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas _ n)).2
      ((ne_ae' hN).mono fun t av ht => ?_))
    have eq : (⟨d,J,FHG.perW i,G,⟨n,t,ev⟩⟩ : FHG.THist) = path d J G i (lst t ev) :=
      (path_lst d J G i t ev).symm
    by_cases z : FHG.weightT P g y Φ ⟨d,J,FHG.perW i,G,⟨n,t,ev⟩⟩ = 0
    · rw [z,zero_mul]; exact zero_le _
    have b : f ⟨d,J,FHG.perW i,G,⟨n,t,ev⟩⟩ ≤ E (G.E + bill q 0 T t - A) := by
      have p := (Nat.cast_nonneg n).trans (bill_ge q 0 T t)
      have k : (0:ℝ) ≤ G.E := Nat.cast_nonneg _
      rcases le_total ((G.E:ℝ)+bill q 0 T t) A with c|c
      · rw [eq] at z ⊢
        exact (light i n t ev ht av z c).trans (E_le (by linarith))
      · refine (f1 _).trans ?_
        rw [← E_zero]
        exact E_le (by linarith)
    refine (mul_le_mul' (weight_rates h _ t ev) b).trans (le_of_eq ?_)
    rw [show (G.E:ℝ)+bill q 0 T t-A = (G.E-A)+bill q 0 T t by ring,BP.E_add,
      show baseCost P.τ*tvol d J+G.E-A = baseCost P.τ*tvol d J+(G.E-A) by ring,BP.E_add]
    change _ = _ * (_ * E (bill q (FHG.tbox d J).t0 T t))
    rw [t0]
    ring
  have words : ((Fintype.card (PA.KT d) : ℕ) : ℝ≥0∞) ≤ E (2*(d:ℝ)^2) := by
    have c : Fintype.card (PA.KT d) = 4^(d*d) := by
      change Fintype.card (Fin d × Fin d → Letter) = _
      rw [Fintype.card_fun,FH.HX.U.card_let,Fintype.card_prod,Fintype.card_fin]
    rw [c,← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have e2 : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ)
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]; nlinarith
    calc ((4^(d*d):ℕ):ℝ) = 4^(d*d) := by push_cast; rfl
      _ ≤ Real.exp 2^(d*d) := pow_le_pow_left₀ (by norm_num) e2 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have edge : FHG.er (g^(Finset.univ.filter fun v => (G.node v).src ≠ 0).card *
      Real.exp (FHG.edgeXT G y.vec)) ≤ E G.E := by
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ h.low h.high)).trans
      (Real.exp_le_exp.mpr (abs_le.mp (fold_edge F h.field)).2)
  unfold FHG.ZT
  refine (mul_le_mul' edge ((Finset.sum_le_sum fun i _ => core i).trans ?_)).trans
    (b:=E G.E*(E (2*(d:ℝ)^2)*(E (baseCost P.τ*tvol d J + G.E - A) *
      E (speed (boost P.τ)*(d:ℝ)^2*J+1)))) ?_
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_right' words _
  · rw [← BP.E_add,← BP.E_add,← BP.E_add]
    apply E_le
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast h.hd
    have j1 : (1:ℝ) ≤ J := by exact_mod_cast h.hj
    have a : (d:ℝ)^2 ≤ (d:ℝ)^2*J := le_mul_of_one_le_right (by positivity) j1
    have b : 1 ≤ (d:ℝ)^2 := one_le_pow₀ d1
    unfold tvol
    linarith

#print axioms weight_rates
#print axioms moment
end P84B
