/-
I4_Item5. `V84K.Item5`: the term u{0,3} u{1,2} of (H22), term 6 of H.13. For J ∣ m, m ≥ J the term
T4 m 5 EQUALS `J86D.item6` of explicit mixed coefficients `gg`; no error γ is used. Constant of the
product: 1 (`1 ≤ cs.product`), whatever the number of bins: the sup over the density time is inside
the sum over the event bins (`sup_mass`).
-/
import FH.I4_Coef
import FH.V84K_Lift

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I4
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K
open FH.Q84.Need (cutO cutV)
open FH.J86D (Mixed contract block Valid Shifted pad pad_le pad_nn entry entry_nonneg)

/-! ### contraction of coefficients which are sums over bins -/
section con
variable {L J : ℕ} [NeZero L] {K : Type} [Fintype K] (f : Link L → HI.Site L → ℝ)

theorem collapse {A X : Type} [Fintype A] [Fintype X] (g : A → A → ℂ) (p q : X) :
    ∑ i : A × X, ∑ j : A × X, (if p = i.2 then (if q = j.2 then g i.1 j.1 else 0) else 0) = ∑ a, ∑ a', g a a' := by
  simp only [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]

theorem contract_bins (c : K → Fin J) (H : Link L → Link L → K → K → HI.Site L → HI.Site L → ℂ) :
    contract f (fun i j y x => ∑ k, ∑ l, if c k = i.2 ∧ c l = j.2 then H i.1 j.1 k l y x else 0) =
      ∑ k, ∑ l, ∑ e, ∑ e', ∑ y, ∑ x, (f e' y : ℂ) * H e e' k l y x * (f e x : ℂ) := by
  unfold contract block
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← FH.K8.shuf6 (fun k l (i j : J86D.Hit L J) y x => (f j.1 y : ℂ) * (if c k = i.2 ∧ c l = j.2 then H i.1 j.1 k l y x else 0) * (f i.1 x : ℂ))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have e (i j : J86D.Hit L J) : ∑ y, ∑ x, (f j.1 y : ℂ) * (if c k = i.2 ∧ c l = j.2 then H i.1 j.1 k l y x else 0) * (f i.1 x : ℂ) =
      if c k = i.2 then (if c l = j.2 then ∑ y, ∑ x, (f j.1 y : ℂ) * H i.1 j.1 k l y x * (f i.1 x : ℂ) else 0) else 0 := by
    by_cases h1 : c k = i.2 <;> by_cases h2 : c l = j.2 <;> simp [h1, h2]
  simp only [e]
  convert collapse (fun a a' => ∑ y, ∑ x, (f a' y : ℂ) * H a a' k l y x * (f a x : ℂ)) (c k) (c l)

theorem contract_av (G : Bool → Bool → Mixed L J) :
    contract f (fun i j y x => avB fun s s' => G s s' i j y x) = avB fun s s' => contract f (G s s') := by
  unfold contract block
  have e (i j : J86D.Hit L J) (y x) : (f j.1 y : ℂ) * (avB fun s s' => G s s' i j y x) * (f i.1 x : ℂ) =
      avB fun s s' => (f j.1 y : ℂ) * G s s' i j y x * (f i.1 x : ℂ) := by
    unfold avB; simp only [Fintype.sum_bool]; ring
  simp only [e, avB_sum]
end con

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

theorem ptm (J : ℕ) [NeZero J] (m : ℕ) (s : Bool) (k : ℕ) : 0 ≤ V84S.pt J m 1 s k ∧ V84S.pt J m 1 s k ≤ J := pt_mem (Jpos J) m 1 s k

variable (b ε P hor c R₀ N ρ τ) in
/-- the two mixed coefficients for given signs and bins -/
def hh (a : Link d → E) (m : ℕ) (p : Lab' b ε P hor d J c R₀ N × Lab' b ε P hor d J c R₀ N) (γ : HB d J) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) (y x : HI.Site d) : ℂ :=
  ed b ε P hor c R₀ N ρ τ m 0 3 _ (ptm J m s' l) γ p.1.1 k (a e) y * ed b ε P hor c R₀ N ρ τ m 2 1 _ (ptm J m s k) γ p.2.1 l (a e') x

variable (b ε P hor c R₀ N ρ τ) in
/-- **the coefficients of item 6** -/
def gg (a : Link d → E) (m : ℕ) (p : Lab' b ε P hor d J c R₀ N × Lab' b ε P hor d J c R₀ N) (γ : HB d J) : Mixed d J :=
  fun i j y x => avB fun s s' => ∑ k, ∑ l, if cel J m k = i.2 ∧ cel J m l = j.2 then
    hh b ε P hor c R₀ N ρ τ a m p γ s s' i.1 j.1 k l y x else 0

/-- the term for given signs and bins -/
theorem i4_five [Fintype (Lab' b ε P hor d J c R₀ N)] (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 5 γ =
      ∑ p : Lab' b ε P hor d J c R₀ N × Lab' b ε P hor d J c R₀ N, ∑ y, ∑ x,
        (f e' y : ℂ) * hh b ε P hor c R₀ N ρ τ a m p γ s s' e e' k l y x * (f e x : ℂ) := by
  set Φ := (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅ with hΦ
  have onl (v) : Φ v = ∑ α : Lab' b ε P hor d J c R₀ N, cj b ε P hor c R₀ N ρ τ m _ (u4_mem J m s s' k l) γ α.1 v := FH.K8.on_lab _ _ _ γ v
  have h1 : V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {0,3} =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ y, (f e' y : ℂ) * ed b ε P hor c R₀ N ρ τ m 0 3 _ (ptm J m s' l) γ α.1 k (a e) y := by
    rw [Sw.blk_two _ (by decide)]
    change ∑ z, ptest k (a e) z * ∑ z1, V84Z.row (f e') true z1 * _ = _
    rw [test_sum, row_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [onl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => congrArg _ (ed_read m _ (u4_mem J m s s' k l) 0 3 true γ α.1 k (a e) y)
  have h2 : V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {1,2} =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ x, (f e x : ℂ) * ed b ε P hor c R₀ N ρ τ m 2 1 _ (ptm J m s k) γ α.1 l (a e') x := by
    rw [Sw.blk_two _ (by decide)]
    change ∑ z, V84Z.row (f e) false z * ∑ z1, ptest l (a e') z1 * _ = _
    rw [row_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [test_sum, onl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => congrArg _ ?_
    refine Eq.trans ?_ (ed_read m _ (u4_mem J m s s' k l) 2 1 false γ α.1 l (a e') x)
    exact congrArg _ (tw_comm (by decide) _ _)
  change V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {0,3} * V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {1,2} = _
  rw [h1, h2, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  unfold hh; ring

/-- the identity at every history -/
theorem five_eq [Fintype (Lab' b ε P hor d J c R₀ N)] (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (γ : HB d J) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 5 γ) =
      ∑ p, contract f (gg b ε P hor c R₀ N ρ τ a m p γ) := by
  have h (p) : contract f (gg b ε P hor c R₀ N ρ τ a m p γ) = avB fun s s' => ∑ k, ∑ l, ∑ e, ∑ e', ∑ y, ∑ x,
      (f e' y : ℂ) * hh b ε P hor c R₀ N ρ τ a m p γ s s' e e' k l y x * (f e x : ℂ) := by
    unfold gg
    rw [contract_av]
    congr 1
    funext s s'
    exact contract_bins f (cel J m) fun e e' k l y x => hh b ε P hor c R₀ N ρ τ a m p γ s s' e e' k l y x
  simp only [h, i4_five]
  rw [← avB_sum]
  congr 1
  funext s s'
  exact FH.K8.shuf5 _

/-! ### admissibility -/
section adm
variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a)

theorem ed_den (hl : DenLoc b ε P hor d J c R₀ N) {m : ℕ} {i j : Fin 4} {t : ℝ} {ht : 0 ≤ t ∧ t ≤ J} {γ : HB d J} (hγ : γ ∈ Tz d J)
    (α : Lab' b ε P hor d J c R₀ N) {k : Fin (m^2)} {e : E} {y : HI.Site d} {t' : Fin J} (h0 : (t':ℝ) ≤ t) (h1 : t ≤ t' + 1)
    (h : ed b ε P hor c R₀ N ρ τ m i j t ht γ α.1 k e y ≠ 0) : (y,t') ∈ (book F hF).X α := by
  by_contra hc
  exact h (hl (fun _ : Unit => t) (fun _ => ht) _ _ () (vP d y) t' h0 h1 α.1 (fun h' => hc (cl_units h')) γ hγ ∅ _ ⟨j, tw_j _ _ _ _⟩)

/-- the cut slope of the slot e is near x, bin by bin -/
def NearAll (J : ℕ) [NeZero J] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) : Prop :=
  ∀ m : ℕ, 0 < m → J ∣ m → ∀ (k : Fin (m^2)) (e : Link d),
    FH.K9.Near b ε hor (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) (k,a e) (vP d e.fst) (cel J m k)

theorem nearAll {q : Couplings b ε hor d} {a : Link d → E} (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ))) (hq : FH.W13.Repairs.LocalC q) :
    NearAll J ρ τ a := fun m hm hd k e => by
  have := FH.K8.near_cut (ρ := ρ) (τ := τ) (a := a) ao av hq (pow_pos hm 2) (dvd_pow hd two_ne_zero) k e
  rwa [cel_eq] at this

theorem ed_ev {a : Link d → E} (hn : NearAll J ρ τ a) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) {m : ℕ} (hm : 0 < m) (hd : J ∣ m) {i j : Fin 4} (hij : i ≠ j)
    {t : ℝ} {ht : 0 ≤ t ∧ t ≤ J} {γ : HB d J} (hγ : γ ∈ Tz d J) (α : Lab' b ε P hor d J c R₀ N) {k : Fin (m^2)} {e : Link d} {y : HI.Site d}
    (h : ed b ε P hor c R₀ N ρ τ m i j t ht γ α.1 k (a e) y ≠ 0) : (e.fst,cel J m k) ∈ (book F hF).X α := by
  by_contra hc
  exact h (hev _ _ _ _ _ _ (hn m hm hd k e) α.1 (fun h' => hc (cl_units h')) γ hγ ∅ _ ⟨i, tw_i hij _ _⟩)

theorem ed_zero {m : ℕ} {t : ℝ} {ht : 0 ≤ t ∧ t ≤ J} (hz : ZeroT b ε P hor d J c R₀ N (Readout.sample (fun _ : Unit => t) fun _ => ht)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))) {i j : Fin 4} (hij : i ≠ j) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (α) (k : Fin (m^2)) (e : E) : ∑ y, ed b ε P hor c R₀ N ρ τ m i j t ht γ α k e y = 0 := by
  have h := congrFun (zeroSum_iff.1 (hz α γ hγ ∅ ()) j) (update vacant i (some (.inr (k,e))))
  rw [hit_apply, if_pos (by rw [Function.update_of_ne hij.symm]; rfl)] at h
  refine Eq.trans ?_ h
  rw [← Equiv.sum_comp (vP d)]
  rfl

theorem gg_valid (h8 : LDom b ε P hor d J c R₀ N 8 F) {T' : Type} [Fintype T'] {r₀ : Readout J T'} (hp : Interface.Probes b ε hor d J r₀ ρ τ 8)
    (hl : DenLoc b ε P hor d J c R₀ N) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) {a : Link d → E} (hn : NearAll J ρ τ a)
    {m : ℕ} (hz : ∀ (t : ℝ) (ht : 0 ≤ t ∧ t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample (fun _ : Unit => t) fun _ => ht)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hm : 0 < m) (hJm : J ≤ m) (hd : J ∣ m) {A : ℝ} (hA : 1 ≤ A) {γ : HB d J} (hγ : γ ∈ Tz d J) (p) :
    Valid (pad (J86.E.nearby J) (entry (book F hF) p.1)) (pad (J86.E.nearby J) (entry (book F hF) p.2)) A (gg b ε P hor c R₀ N ρ τ a m p γ) := by
  have zz {ι : Type} [Fintype ι] {G : Bool → Bool → ι → ℂ} (h : ∀ s s', ∑ y, G s s' y = 0) : ∑ y, avB (fun s s' => G s s' y) = 0 := by
    rw [← avB_sum]; simp only [h]; simp [avB]
  constructor
  · intro i j x
    refine zz fun s s' => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · unfold hh
      rw [← Finset.sum_mul, ed_zero (hz _ _) (by decide) hγ, zero_mul]
    · simp
  · intro i j y
    refine zz fun s s' => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · unfold hh
      rw [← Finset.mul_sum, ed_zero (hz _ _) (by decide) hγ, mul_zero]
    · simp
  · intro i j ξ ξ'
    set y := i.1.1 + ξ with hy
    set x := j.1.1 + ξ' with hx
    have pn (α : Lab' b ε P hor d J c R₀ N) := pad_nn (J86.E.nearby J) (entry_nonneg (book F hF) α)
    refine avB_norm fun s s' => ?_
    by_cases hall : ∀ k l, (if cel J m k = i.2 ∧ cel J m l = j.2 then hh b ε P hor c R₀ N ρ τ a m p γ s s' i.1 j.1 k l y x else 0) = 0
    · simp only [hall, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (zero_le_one.trans hA) (mul_nonneg (pn _ _ _) (pn _ _ _))
    push_neg at hall
    obtain ⟨k₀,l₀,h0⟩ := hall
    split_ifs at h0 with hc
    swap
    · exact absurd rfl h0
    unfold hh at h0
    have n1 := left_ne_zero_of_mul h0
    have n2 := right_ne_zero_of_mul h0
    obtain ⟨t1,i1,a1,b1⟩ := pt_cel (J := J) hJm s' l₀
    obtain ⟨t2,i2,a2,b2⟩ := pt_cel (J := J) hJm s k₀
    rw [hc.2] at i1
    rw [hc.1] at i2
    have m1 : F p.1.1 ≤ pad (J86.E.nearby J) (entry (book F hF) p.1) i (ξ,j.2) := by
      refine le_trans (le_of_eq ?_) (pad_le (entry_nonneg (book F hF) p.1) i ξ i1)
      have o1 := ed_ev hF hn hev hm hd (by decide) hγ p.1 n1
      rw [hc.1] at o1
      have o2 := ed_den hF hl hγ p.1 a1 b1 n1
      unfold FH.J86D.entry
      rw [if_pos (show J86D.origin i ∈ _ from o1), if_pos (show J86D.shift i (ξ,t1) ∈ _ from o2)]
      rfl
    have m2 : F p.2.1 ≤ pad (J86.E.nearby J) (entry (book F hF) p.2) j (ξ',i.2) := by
      refine le_trans (le_of_eq ?_) (pad_le (entry_nonneg (book F hF) p.2) j ξ' i2)
      have o1 := ed_ev hF hn hev hm hd (by decide) hγ p.2 n2
      rw [hc.2] at o1
      have o2 := ed_den hF hl hγ p.2 a2 b2 n2
      unfold FH.J86D.entry
      rw [if_pos (show J86D.origin j ∈ _ from o1), if_pos (show J86D.shift j (ξ',t2) ∈ _ from o2)]
      rfl
    haveI : Nonempty (Fin (m^2)) := ⟨k₀⟩
    let W := fun (k l : Fin (m^2)) => ‖ed b ε P hor c R₀ N ρ τ m 0 3 _ (ptm J m s' l) γ p.1.1 k (a i.1) y‖
    let W' := fun (l k : Fin (m^2)) => ‖ed b ε P hor c R₀ N ρ τ m 2 1 _ (ptm J m s k) γ p.2.1 l (a j.1) x‖
    choose r hr using fun k => Finite.exists_max (W k)
    choose r' hr' using fun l => Finite.exists_max (W' l)
    have s1 : ∑ k, W k (r k) ≤ F p.1.1 := sup_mass h8 hp m (fun l : Fin (m^2) => V84S.pt J m 1 s' l) (fun l => ptm J m s' l) (by decide) hγ p.1.1 (a i.1) y r
    have s2 : ∑ l, W' l (r' l) ≤ F p.2.1 := sup_mass h8 hp m (fun k : Fin (m^2) => V84S.pt J m 1 s k) (fun k => ptm J m s k) (by decide) hγ p.2.1 (a j.1) x r'
    calc ‖∑ k, ∑ l, if cel J m k = i.2 ∧ cel J m l = j.2 then hh b ε P hor c R₀ N ρ τ a m p γ s s' i.1 j.1 k l y x else 0‖
        ≤ ∑ k, ∑ l, W k (r k) * W' l (r' l) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          split_ifs
          · unfold hh
            rw [norm_mul]
            exact mul_le_mul (hr k l) (hr' l k) (norm_nonneg _) (norm_nonneg _)
          · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ = (∑ k, W k (r k)) * ∑ l, W' l (r' l) := (Finset.sum_mul_sum _ _ _ _).symm
      _ ≤ F p.1.1 * F p.2.1 := mul_le_mul s1 s2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hF _)
      _ ≤ _ := mul_le_mul m1 m2 (hF _) (pn _ _ _)
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (pn _ _ _) (pn _ _ _)) hA
end adm

/-- **`Item5`** from the named inputs -/
theorem item5_of [Countable (Lab' b ε P hor d J c R₀ N)] (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {T' : Type} [Fintype T'] {r₀ : Readout J T'} (hp : Interface.Probes b ε hor d J r₀ ρ τ 8)
    (hl : DenLoc b ε P hor d J c R₀ N) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) {a : Link d → E} (hn : NearAll J ρ τ a)
    (hz : ∀ (m : ℕ) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample (fun _ : Unit => t) fun _ => ht)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hs : ∀ (m : ℕ) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ J) (α v), AEStronglyMeasurable (fun γ => cj b ε P hor c R₀ N ρ τ m (fun _ : Unit => t) (fun _ => ht) γ α v)
      (Interface.law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (hI : ∀ m s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 5) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.product) :
    Item5 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ (book F hF) (J86.E.nearby J) f o cs a ρ τ := by
  intro g hg
  filter_upwards [eventually_ge_atTop J] with m hm hd
  have m0 : 0 < m := jpos.trans_le hm
  refine ⟨_, ⟨gg b ε P hor c R₀ N ρ τ a m, ⟨fun p i j y x => ?_, ?_⟩, rfl⟩, ?_⟩
  · unfold gg avB
    simp only [div_eq_mul_inv]
    refine AEStronglyMeasurable.mul_const ?_ _
    refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_
    split_ifs
    · exact (hs m _ _ _ _).mul (hs m _ _ _ _)
    · exact aestronglyMeasurable_const
  · filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact fun p => gg_valid hF h8 hp hl hev hn (hz m) m0 hm hd hc hγ p
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hg.le)
    haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
    letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
    letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
    rw [(T4_int f o a m 5 (hI m)).2]
    unfold J86D.item6
    refine integral_congr_ae (ae_of_all _ fun γ => ?_)
    dsimp only
    rw [five_eq, tsum_fintype]
end FH.I4
#print axioms FH.I4.five_eq
#print axioms FH.I4.gg_valid
#print axioms FH.I4.item5_of
