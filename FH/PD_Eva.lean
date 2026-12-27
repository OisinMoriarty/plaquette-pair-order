/-
FH.PD_Eva: **(a), third part: the ordered product with prescribed labels = signed weight of the marked configuration × ordinary evolution between the ports.**
`Tw_eq`: the integrand of `trace_ref` is zero unless the marked data are valid (labels agree along the failed pieces, also through the seam), and then it is
`∏_k (sign (A19) with ALL failed sites · local entry) · exp(-∫ r(failed labels)) · WP`, `WP` = ordinary evolution through the ports. No axioms, no `sorry`.
-/
import FH.PD_Ref
import FH.PC_A8
open MeasureTheory Matrix FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
abbrev mk (α : S → Y.Λ) : S → Option Y.Λ := fun x => mask (α x)
lemma mask_par (l : Y.Λ) : (mask l).elim 0 Y.par = Y.par l := by
  unfold mask; split_ifs with h
  · exact (Y.hpar l h).symm
  · rfl
/-- (A19) for the letters -/
def H19 (Mf : Y.ι → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) : Prop := ∀ l β α, open Classical in Mf l β α = if ∀ x, x ∉ Y.X l → β x = α x then
  AR.sg (∑ x ∈ Y.X l, (Y.par (β x) + Y.par (α x)) * ∑ z ∈ Finset.univ.filter (fun z => z ∉ Y.X l ∧ z < x), Y.par (α z)) *
    Mf l (fun x => if x ∈ Y.X l then β x else Y.e) (fun x => if x ∈ Y.X l then α x else Y.e) else 0
/-- labels of a vertex vanish off its set -/
def Off (v : Y.V) : Prop := ∀ x, x ∉ Y.X v.1 → v.2.1 x = Y.e ∧ v.2.2 x = Y.e
/-- sign exponent of a vertex in the state `η` of failed labels -/
def sgE (v : Y.V) (η : S → Option Y.Λ) : ZMod 2 := ∑ x ∈ Y.X v.1, (Y.par (v.2.2 x) + Y.par (v.2.1 x)) * ∑ y ∈ Finset.univ.filter (fun y => y ∉ Y.X v.1 ∧ y < x), (η y).elim 0 Y.par
/-- `∫ r` along the failed pieces, recursively -/
def dec (r : (S → Option Y.Λ) → ℝ) (η : S → Option Y.Λ) : (n : ℕ) → (Fin n → Y.V) → (Fin n → ℝ) → ℝ → ℝ
  | 0, _, _, t => t * r η
  | n+1, v, u, t => (t - u (Fin.last n)) * r (stk v η (n+1)) + dec r η n (Fin.init v) (Fin.init u) (u (Fin.last n))
lemma stk_init {n : ℕ} (v : Fin (n+1) → Y.V) (η : S → Option Y.Λ) : ∀ k ≤ n, stk v η k = stk (Fin.init v) η k
  | 0, _ => rfl
  | k+1, h => by
    funext x
    show (if h : k < n + 1 then (if x ∈ Y.X (v ⟨k, h⟩).1 then mask ((v ⟨k, h⟩).2.2 x) else stk v η k x) else stk v η k x) = (if h : k < n then (if x ∈ Y.X (Fin.init v ⟨k, h⟩).1 then mask ((Fin.init v ⟨k, h⟩).2.2 x) else stk (Fin.init v) η k x) else stk (Fin.init v) η k x)
    rw [dif_pos (by omega), dif_pos (by omega), stk_init v η k (by omega)]; rfl
lemma stk_last {n : ℕ} (v : Fin (n+1) → Y.V) (η : S → Option Y.Λ) : stk v η (n+1) = fun x => if x ∈ Y.X (v (Fin.last n)).1 then mask ((v (Fin.last n)).2.2 x) else stk (Fin.init v) η n x := by
  funext x
  show (if h : n < n + 1 then (if x ∈ Y.X (v ⟨n, h⟩).1 then mask ((v ⟨n, h⟩).2.2 x) else stk v η n x) else stk v η n x) = _
  rw [dif_pos (by omega), stk_init v η n le_rfl]; rfl
/-- the ordinary evolution keeps the failed labels -/
def Keep (Vo : ℝ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) : Prop := ∀ s β α, Vo s β α ≠ 0 → mk β = mk α
variable {Vo V : ℝ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ} {Mf : Y.ι → Matrix (S → Y.Λ) (S → Y.Λ) ℂ}
abbrev prt (v : Y.V) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := port v
lemma prt_ne {v : Y.V} {γ δ : S → Y.Λ} (h : prt v γ δ ≠ 0) : (∀ x ∈ Y.X v.1, δ x = v.2.1 x ∧ γ x = v.2.2 x) ∧ ∀ x, x ∉ Y.X v.1 → γ x = δ x := by
  unfold prt port at h; by_contra k; exact h (if_neg k)
/-- nonzero ordinary products have consistent failed labels -/
lemma chP_ne (hk : Keep Vo) : ∀ (n : ℕ) (v : Fin n → Y.V) (u : Fin n → ℝ) (t : ℝ) (β α : S → Y.Λ), ch Vo prt n v u t β α ≠ 0 →
    (∀ k : Fin n, ∀ x ∈ Y.X (v k).1, stk v (mk α) k x = mask ((v k).2.1 x)) ∧ stk v (mk α) n = mk β := by
  intro n; induction n with
  | zero => intro v u t β α h; exact ⟨fun k => k.elim0, (hk _ _ _ h).symm⟩
  | succ n ih =>
    intro v u t β α h
    obtain ⟨δ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h : (Vo (t - u (Fin.last n)) * prt (v (Fin.last n)) * ch Vo prt n (Fin.init v) (Fin.init u) (u (Fin.last n))) β α ≠ 0)
    have h2 := right_ne_zero_of_mul h1; have h3 := left_ne_zero_of_mul h1
    obtain ⟨γ, -, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    have kp := hk _ _ _ (left_ne_zero_of_mul h4); obtain ⟨p1, p2⟩ := prt_ne (right_ne_zero_of_mul h4)
    obtain ⟨i1, i2⟩ := ih _ _ _ _ _ h2
    refine ⟨fun k => ?_, ?_⟩
    · refine Fin.lastCases (fun x hx => ?_) (fun k x hx => ?_) k
      · show stk v (mk α) n x = _
        rw [stk_init v _ n le_rfl, i2]; exact congrArg mask (p1 x hx).1
      · show stk v (mk α) k x = _
        rw [stk_init v _ k k.2.le]; exact i1 k x hx
    · rw [stk_last, kp]; funext x; split_ifs with hx
      · exact (congrArg mask (p1 x hx).2).symm
      · rw [i2]; exact (congrArg mask (p2 x hx)).symm
open Classical in
theorem ch_eval {r : (S → Option Y.Λ) → ℝ} (hk : Keep Vo) (hV : ∀ s β α, V s β α = (Real.exp (-(s * r (mk α))) : ℂ) * Vo s β α) (h19 : H19 Mf) :
    ∀ (n : ℕ) (v : Fin n → Y.V) (u : Fin n → ℝ) (t : ℝ) (β α : S → Y.Λ), ch V (MvF Mf) n v u t β α = if ∀ k, Off (v k) then
      (∏ k : Fin n, AR.sg (sgE (v k) (stk v (mk α) k)) * Mf (v k).1 (v k).2.2 (v k).2.1) * (Real.exp (-dec r (mk α) n v u t) : ℂ) * ch Vo prt n v u t β α else 0 := by
  intro n; induction n with
  | zero => intro v u t β α; rw [if_pos fun k => k.elim0]; show V t β α = _; rw [hV]; simp [ch, dec]
  | succ n ih =>
    intro v u t β α
    have e1 : ch V (MvF Mf) (n+1) v u t β α = ∑ δ, (∑ γ, V (t - u (Fin.last n)) β γ * MvF Mf (v (Fin.last n)) γ δ) * ch V (MvF Mf) n (Fin.init v) (Fin.init u) (u (Fin.last n)) δ α := by
      show (V (t - u (Fin.last n)) * MvF Mf (v (Fin.last n)) * ch V (MvF Mf) n (Fin.init v) (Fin.init u) (u (Fin.last n))) β α = _
      rw [mul_apply]; exact Finset.sum_congr rfl fun δ _ => by rw [mul_apply]
    have e2 : ch Vo prt (n+1) v u t β α = ∑ δ, (∑ γ, Vo (t - u (Fin.last n)) β γ * prt (v (Fin.last n)) γ δ) * ch Vo prt n (Fin.init v) (Fin.init u) (u (Fin.last n)) δ α := by
      show (Vo (t - u (Fin.last n)) * prt (v (Fin.last n)) * ch Vo prt n (Fin.init v) (Fin.init u) (u (Fin.last n))) β α = _
      rw [mul_apply]; exact Finset.sum_congr rfl fun δ _ => by rw [mul_apply]
    rw [e1]; simp only [ih]
    by_cases o : ∀ k, Off (v k)
    swap
    · rw [if_neg o]
      refine Finset.sum_eq_zero fun δ _ => ?_
      by_cases o1 : ∀ k, Off (Fin.init v k)
      · have o2 : ¬ Off (v (Fin.last n)) := fun q => o fun k => Fin.lastCases q (fun k => o1 k) k
        rw [Finset.sum_eq_zero fun γ _ => ?_, zero_mul]
        unfold MvF; rw [if_neg fun q => o2 q.1, mul_zero]
      · rw [if_neg o1, mul_zero]
    rw [if_pos o, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [if_pos (show ∀ k : Fin n, Off (Fin.init v k) from fun k => o k.castSucc)]
    by_cases z : ch Vo prt n (Fin.init v) (Fin.init u) (u (Fin.last n)) δ α = 0
    · rw [z]; ring
    obtain ⟨-, i2⟩ := chP_ne hk _ _ _ _ _ _ z
    have key : ∀ γ, V (t - u (Fin.last n)) β γ * MvF Mf (v (Fin.last n)) γ δ = (AR.sg (sgE (v (Fin.last n)) (stk v (mk α) n)) * Mf (v (Fin.last n)).1 (v (Fin.last n)).2.2 (v (Fin.last n)).2.1) *
        (Real.exp (-((t - u (Fin.last n)) * r (stk v (mk α) (n+1)))) : ℂ) * (Vo (t - u (Fin.last n)) β γ * prt (v (Fin.last n)) γ δ) := fun γ => by
      have ov := o (Fin.last n)
      by_cases p : (∀ x ∈ Y.X (v (Fin.last n)).1, δ x = (v (Fin.last n)).2.1 x ∧ γ x = (v (Fin.last n)).2.2 x) ∧ ∀ x, x ∉ Y.X (v (Fin.last n)).1 → γ x = δ x
      · have p1 : prt (v (Fin.last n)) γ δ = 1 := if_pos p
        have p2 : MvF Mf (v (Fin.last n)) γ δ = Mf (v (Fin.last n)).1 γ δ := if_pos ⟨ov, p⟩
        have mγ : mk γ = stk v (mk α) (n+1) := by
          rw [stk_last]; funext x; dsimp only; split_ifs with hx
          · exact congrArg mask (p.1 x hx).2
          · rw [i2]; exact congrArg mask (p.2 x hx)
        rw [p1, p2, hV, mγ, h19, if_pos p.2]
        have a1 : (fun x => if x ∈ Y.X (v (Fin.last n)).1 then γ x else Y.e) = (v (Fin.last n)).2.2 := by
          funext x; split_ifs with hx; exacts [(p.1 x hx).2, (ov x hx).2.symm]
        have a2 : (fun x => if x ∈ Y.X (v (Fin.last n)).1 then δ x else Y.e) = (v (Fin.last n)).2.1 := by
          funext x; split_ifs with hx; exacts [(p.1 x hx).1, (ov x hx).1.symm]
        have a3 : (∑ x ∈ Y.X (v (Fin.last n)).1, (Y.par (γ x) + Y.par (δ x)) * ∑ z ∈ Finset.univ.filter (fun z => z ∉ Y.X (v (Fin.last n)).1 ∧ z < x), Y.par (δ z)) = sgE (v (Fin.last n)) (stk v (mk α) n) := by
          unfold sgE; rw [stk_init v _ n le_rfl, i2]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(p.1 x hx).1, (p.1 x hx).2]; congr 1; exact Finset.sum_congr rfl fun z _ => (mask_par (δ z)).symm
        rw [a1, a2, a3]; ring
      · have p1 : prt (v (Fin.last n)) γ δ = 0 := if_neg p
        have p2 : MvF Mf (v (Fin.last n)) γ δ = 0 := if_neg fun q => p q.2
        rw [p1, p2]; ring
    simp only [key]; rw [← Finset.mul_sum, Fin.prod_univ_castSucc]
    have s1 : ∀ k : Fin n, stk v (mk α) (k.castSucc : ℕ) = stk (Fin.init v) (mk α) k := fun k => stk_init v _ k k.2.le
    simp only [s1]
    have d1 : dec r (mk α) (n+1) v u t = (t - u (Fin.last n)) * r (stk v (mk α) (n+1)) + dec r (mk α) n (Fin.init v) (Fin.init u) (u (Fin.last n)) := rfl
    rw [d1, neg_add, Real.exp_add]; push_cast
    show _ * ((∏ k : Fin n, AR.sg (sgE (v k.castSucc) (stk (Fin.init v) (mk α) k)) * Mf (v k.castSucc).1 (v k.castSucc).2.2 (v k.castSucc).2.1) * _ * _) = _
    ring
/-- `dec` is the integral along the failed pieces -/
theorem dec_int (r : (S → Option Y.Λ) → ℝ) (η : S → Option Y.Λ) : ∀ (n : ℕ) (v : Fin n → Y.V) (u : Fin n → ℝ) (t : ℝ), 0 ≤ t → u ∈ Simp n t →
    dec r η n v u t = ∫ s in (0:ℝ)..t, r (stk v η (Nt u s)) := by
  intro n; induction n with
  | zero =>
    intro v u t ht _
    have : ∀ s, stk v η (Nt u s) = η := fun s => by have : Nt u s = 0 := by unfold Nt; simp
                                                    rw [this]; rfl
    simp only [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; rfl
  | succ n ih =>
    intro v u t ht hu
    have hl := hu.1 (Fin.last n)
    have hi : (Fin.init u : Fin n → ℝ) ∈ Simp n (u (Fin.last n)) := ⟨fun i => ⟨(hu.1 i.castSucc).1, hu.2 (Fin.castSucc_lt_last i)⟩, fun i j hij => hu.2 (Fin.castSucc_lt_castSucc_iff.2 hij)⟩
    have n1 : ∀ s, u (Fin.last n) ≤ s → Nt u s = n + 1 := fun s hs => by
      unfold Nt; rw [Finset.filter_true_of_mem fun k _ => (hu.2.monotone (Fin.le_last k)).trans hs]; simp
    have n2 : ∀ s, s < u (Fin.last n) → Nt u s = Nt (Fin.init u) s ∧ Nt u s ≤ n := fun s hs => by
      have e : Nt u s = Nt (Fin.init u) s := by
        unfold Nt; rw [Fin.univ_castSuccEmb, Finset.filter_cons, if_neg (not_le.2 hs), Finset.filter_map, Finset.card_map]; rfl
      exact ⟨e, e ▸ (Finset.card_le_univ _).trans (by simp)⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (FH.PC.A8.nf_ii v η u r 0 (u (Fin.last n))) (FH.PC.A8.nf_ii v η u r (u (Fin.last n)) t)]
    refine Eq.trans ?_ (add_comm _ _)
    show (t - u (Fin.last n)) * r (stk v η (n+1)) + dec r η n (Fin.init v) (Fin.init u) (u (Fin.last n)) = _
    congr 1
    · rw [intervalIntegral.integral_congr (g := fun _ => r (stk v η (n+1))) fun s hs => by rw [Set.uIcc_of_le hl.2.le] at hs; dsimp only; rw [n1 s hs.1]]
      rw [intervalIntegral.integral_const, smul_eq_mul]
    · rw [ih _ _ _ hl.1.le hi, intervalIntegral.integral_of_le hl.1.le, intervalIntegral.integral_of_le hl.1.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      obtain ⟨e, le⟩ := n2 s hs.2
      rw [stk_init v η _ le, e]
/-- **ordinary evolution through the ports, periodic** -/
def WP (Vo : ℝ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) (t : ℝ) (ω : Y.Ω) : ℂ := open Classical in
  ∑ α : S → Y.Λ, if mk α = ω.1.2.2 then ch Vo prt ω.1.1 ω.1.2.1 ω.2 t α α else 0
open Classical in
/-- **the integrand in terms of the marked configuration** -/
theorem Tw_eq {r : (S → Option Y.Λ) → ℝ} (hk : Keep Vo) (hV : ∀ s β α, V s β α = (Real.exp (-(s * r (mk α))) : ℂ) * Vo s β α) (h19 : H19 Mf) {t : ℝ} (ht : 0 ≤ t) (ω : Y.Ω) (hu : ω.2 ∈ Simp ω.1.1 t) :
    Tw V Mf t ω = if Valid true ω then (∏ k, AR.sg (sgnv ω k) * Mf (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1) * (Real.exp (-∫ s in (0:ℝ)..t, r (stt ω s)) : ℂ) * WP Vo t ω else 0 := by
  obtain ⟨⟨n, v, η⟩, u⟩ := ω
  show (∑ α : S → Y.Λ, if mk α = η then ch V (MvF Mf) n v u t α α else 0) = _
  have tm : ∀ α, (if mk α = η then ch V (MvF Mf) n v u t α α else 0) = if Valid true (⟨⟨n, v, η⟩, u⟩ : Y.Ω) then
      ((∏ k, AR.sg (sgE (v k) (stk v η k)) * Mf (v k).1 (v k).2.2 (v k).2.1) * (Real.exp (-dec r η n v u t) : ℂ)) * (if mk α = η then ch Vo prt n v u t α α else 0) else 0 := fun α => by
    by_cases e : mk α = η
    · subst e; simp only [if_true]
      rw [ch_eval hk hV h19]
      by_cases z : ch Vo prt n v u t α α = 0
      · simp [z]
      obtain ⟨i1, i2⟩ := chP_ne hk _ _ _ _ _ _ z
      by_cases o : ∀ k, Off (v k)
      · have va : Valid true (⟨⟨n, v, mk α⟩, u⟩ : Y.Ω) := ⟨o, i1, fun x l h => by
          by_contra q; rw [Bool.not_eq_false] at q
          have h : mask (α x) = some l := h
          unfold mask at h; split_ifs at h with c
          rw [Option.some.inj h] at c; exact c q, i2⟩
        rw [if_pos o, if_pos va]
      · rw [if_neg o, if_neg fun q => o q.off]
    · simp [e]
  simp only [tm]
  by_cases va : Valid true (⟨⟨n, v, η⟩, u⟩ : Y.Ω)
  · simp only [if_pos va]; rw [← Finset.mul_sum, dec_int r η n v u t ht hu]; rfl
  · simp only [if_neg va, Finset.sum_const_zero]
end
end FH.PD
#print axioms FH.PD.Tw_eq
