/-
FH.PD_Go: **evolution through ports = integral over free events with the ports inserted in the time order** (abstract form of (b)).
`go F C a l t₀ α T β`: weight of a list of items (free events and ports) with times, started at `α` at `t₀`, ended at `β` at `T`: `∏ C · exp(-∫a)` if every item applies, else 0. `mrg`: insertion of the ports by time.
`path_ports`: the ordered product of `E(s(-a+B))` between the ports is `∑_n ∑_ev ∫ go(mrg ·)`. No axioms, no `sorry`.
-/
import FH.PD_Spl
import FH.PA_Ev
open MeasureTheory FH.AR FH.PA
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section go
variable {K It Ev : Type} [Fintype K] [DecidableEq K] [Fintype Ev] (F : It → K → Option K) (C : It → ℝ) (a : K → ℝ)
def go : List (ℝ × It) → ℝ → K → ℝ → K → ℝ
  | [], t0, α, T, β => if α = β then Real.exp (-((T - t0) * a α)) else 0
  | (s, x) :: l, t0, α, T, β => Real.exp (-((s - t0) * a α)) * C x * (F x α).elim 0 fun α' => go l s α' T β
lemma go_nn (hC : ∀ x, 0 ≤ C x) : ∀ (l : List (ℝ × It)) (t0 α T β), 0 ≤ go F C a l t0 α T β
  | [], t0, α, T, β => by unfold go; split_ifs <;> positivity
  | (s, x) :: l, t0, α, T, β => by
    unfold go; refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (hC x)) ?_
    cases F x α with
    | none => exact le_rfl
    | some γ => exact go_nn hC l s γ T β
lemma go_app (s : ℝ) (x : It) (l₂ : List (ℝ × It)) (T : ℝ) (β : K) : ∀ (l₁ : List (ℝ × It)) (t0 : ℝ) (α : K),
    go F C a (l₁ ++ (s, x) :: l₂) t0 α T β = ∑ γ, go F C a l₁ t0 α s γ * (C x * (F x γ).elim 0 fun γ' => go F C a l₂ s γ' T β)
  | [], t0, α => by
    rw [Finset.sum_eq_single α (fun γ _ h => by rw [go, if_neg (Ne.symm h), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [List.nil_append, go, go, if_pos rfl, mul_assoc]
  | (r, y) :: l₁, t0, α => by
    rw [List.cons_append, go]
    simp only [go]
    cases F y α with
    | none => simp
    | some δ =>
      show Real.exp (-((r - t0) * a α)) * C y * go F C a (l₁ ++ (s, x) :: l₂) r δ T β = _
      rw [go_app s x l₂ T β l₁ r δ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      show _ = Real.exp (-((r - t0) * a α)) * C y * go F C a l₁ r δ s γ * _
      ring
lemma go_sh (s : ℝ) (T : ℝ) (β : K) : ∀ (l : List (ℝ × It)) (t0 : ℝ) (α : K), go F C a (sh s l) (s + t0) α (s + T) β = go F C a l t0 α T β
  | [], t0, α => by show go F C a [] _ _ _ _ = _; rw [go, go, add_sub_add_left_eq_sub]
  | (r, y) :: l, t0, α => by
    show go F C a ((s + r, y) :: sh s l) _ _ _ _ = _
    rw [go, go]; simp only [go_sh s T β l r]; congr 4; ring
/-- items of a second kind -/
def inj (i : Ev → It) (l : List (ℝ × Ev)) : List (ℝ × It) := l.map fun p => (p.1, i p.2)
lemma go_inj (i : Ev → It) (T : ℝ) (β : K) : ∀ (l : List (ℝ × Ev)) (t0 : ℝ) (α : K), go F C a (inj i l) t0 α T β = go (fun e => F (i e)) (fun e => C (i e)) a l t0 α T β
  | [], t0, α => rfl
  | (r, y) :: l, t0, α => by
    show go F C a ((r, i y) :: inj i l) _ _ _ _ = _
    rw [go, go]; simp only [go_inj i T β l r]
omit [Fintype Ev] in
lemma go_lst (f : Ev → K → Option K) (c : Ev → ℝ) : ∀ (n : ℕ) (u : Fin n → ℝ) (ev : Fin n → Ev) (α β : K) (t : ℝ),
    go f c a (lst u ev) 0 α t β = if rn f n ev α = some β then we a f c n u ev α t else 0
  | 0, u, ev, α, β, t => by
    show go f c a [] 0 α t β = if some α = some β then (∏ i : Fin 0, _) * Real.exp (-(t * a α)) else 0
    simp [go]
  | n+1, u, ev, α, β, t => by
    have e : lst u ev = lst (Fin.init u) (Fin.init ev) ++ (u (Fin.last n), ev (Fin.last n)) :: [] := by unfold lst; rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [e, go_app]; simp only [go_lst f c n]
    show _ = if (rn f n (Fin.init ev) α).bind (f (ev (Fin.last n))) = some β then (∏ i, c (ev i)) * Real.exp (-((t - u (Fin.last n)) * ao a ((rn f n (Fin.init ev) α).bind (f (ev (Fin.last n)))) + oc a f n (Fin.init u) (Fin.init ev) α (u (Fin.last n)))) else 0
    cases h : rn f n (Fin.init ev) α with
    | none => simp
    | some γ =>
      rw [Finset.sum_eq_single γ (fun δ _ h => by rw [if_neg (by simpa using Ne.symm h), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp only [Option.bind_some]
      cases k : f (ev (Fin.last n)) γ with
      | none => simp
      | some δ =>
        simp only [Option.elim, go, Option.some.injEq]
        split_ifs with q
        · unfold we ao; simp only [Option.elim]; rw [Fin.prod_univ_castSucc, neg_add, Real.exp_add]
          show (∏ i, c (Fin.init ev i)) * _ * _ = (∏ i : Fin n, c (ev i.castSucc)) * _ * _
          show (∏ i : Fin n, c (ev i.castSucc)) * _ * _ = _
          ring
        · ring
/-! ### insertion -/
/-- insert a port at its time -/
def ins (s : ℝ) (x : It) : List (ℝ × It) → List (ℝ × It)
  | [] => [(s, x)]
  | b :: l => if b.1 < s then b :: ins s x l else (s, x) :: b :: l
def mrg (l : List (ℝ × It)) : (M : ℕ) → (Fin M → ℝ) → (Fin M → It) → List (ℝ × It)
  | 0, _, _ => l
  | M+1, u, x => ins (u (Fin.last M)) (x (Fin.last M)) (mrg l M (Fin.init u) (Fin.init x))
lemma ins_app {s : ℝ} {x : It} : ∀ {l₁ l₂ : List (ℝ × It)}, (∀ b ∈ l₂, s ≤ b.1) → ins s x (l₁ ++ l₂) = ins s x l₁ ++ l₂
  | [], [], _ => rfl
  | [], b :: l₂, h => by show ins s x (b :: l₂) = (s, x) :: b :: l₂; rw [ins, if_neg (not_lt.2 (h b (List.mem_cons_self ..)))]
  | b :: l₁, l₂, h => by
    show ins s x (b :: (l₁ ++ l₂)) = ins s x (b :: l₁) ++ l₂
    rw [ins, ins]; split_ifs
    · rw [ins_app h]; rfl
    · rfl
lemma ins_end {s : ℝ} {x : It} : ∀ {l : List (ℝ × It)}, (∀ b ∈ l, b.1 < s) → ins s x l = l ++ [(s, x)]
  | [], _ => rfl
  | b :: l, h => by rw [ins, if_pos (h b (List.mem_cons_self ..)), ins_end fun c hc => h c (List.mem_cons_of_mem _ hc)]; rfl
lemma ins_perm (s : ℝ) (x : It) : ∀ l : List (ℝ × It), (ins s x l).Perm ((s, x) :: l)
  | [] => .refl _
  | b :: l => by rw [ins]; split_ifs; exacts [((ins_perm s x l).cons b).trans (.swap _ _ _), .refl _]
lemma mrg_perm (l : List (ℝ × It)) : ∀ M (u : Fin M → ℝ) (x : Fin M → It), (mrg l M u x).Perm (l ++ lst u x)
  | 0, u, x => by show l.Perm (l ++ []); rw [List.append_nil]
  | M+1, u, x => by
    have e : lst u x = lst (Fin.init u) (Fin.init x) ++ [(u (Fin.last M), x (Fin.last M))] := by unfold lst; rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [e, ← List.append_assoc, mrg]
    exact (ins_perm _ _ _).trans (((mrg_perm l M _ _).cons _).trans (List.perm_append_singleton _ _).symm)
lemma mrg_app {l₁ l₂ : List (ℝ × It)} : ∀ (M : ℕ) (u : Fin M → ℝ) (x : Fin M → It), (∀ b ∈ l₂, ∀ i, u i ≤ b.1) → mrg (l₁ ++ l₂) M u x = mrg l₁ M u x ++ l₂
  | 0, _, _, _ => rfl
  | M+1, u, x, h => by rw [mrg, mrg, mrg_app M (Fin.init u) (Fin.init x) (fun b hb i => h b hb i.castSucc), ins_app fun b hb => h b hb _]
/-- a functional of lists, measurable in the times and a parameter -/
def Gd {Z : Type} [MeasurableSpace Z] (H : Z → List (ℝ × It) → ℝ) : Prop := ∀ (n : ℕ) (x : Fin n → It), Measurable fun p : Z × (Fin n → ℝ) => H p.1 (lst p.2 x)
lemma lst_cons {n : ℕ} (r : ℝ) (e : It) (u : Fin n → ℝ) (x : Fin n → It) : lst (Fin.cons r u : Fin (n+1) → ℝ) (Fin.cons e x : Fin (n+1) → It) = (r, e) :: lst u x := by
  unfold lst; rw [List.ofFn_succ]; simp
lemma lst_c {n : ℕ} (u : Fin (n+1) → ℝ) (x : Fin (n+1) → It) : lst u x = (u 0, x 0) :: lst (Fin.tail u) (Fin.tail x) := by unfold lst; rw [List.ofFn_succ]; rfl
lemma tail_m {Z : Type} [MeasurableSpace Z] {n : ℕ} : Measurable fun p : Z × (Fin (n+1) → ℝ) => ((p.1, p.2 0), (Fin.tail p.2 : Fin n → ℝ)) :=
  (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)
lemma cons_m {Z : Type} [MeasurableSpace Z] {n : ℕ} : Measurable fun p : (Z × ℝ) × (Fin n → ℝ) => (p.1.1, (Fin.cons p.1.2 p.2 : Fin (n+1) → ℝ)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact measurable_snd.comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd)
lemma Gd.cons {Z : Type} [MeasurableSpace Z] {H : Z → List (ℝ × It) → ℝ} (h : Gd H) (e : It) : Gd (Z := Z × ℝ) fun z l => H z.1 ((z.2, e) :: l) := fun n x => by
  have h1 := (h (n+1) (Fin.cons e x)).comp cons_m
  have h2 : (fun p : (Z × ℝ) × (Fin n → ℝ) => H p.1.1 ((p.1.2, e) :: lst p.2 x)) = (fun p : Z × (Fin (n+1) → ℝ) => H p.1 (lst p.2 (Fin.cons e x))) ∘ fun p : (Z × ℝ) × (Fin n → ℝ) => (p.1.1, (Fin.cons p.1.2 p.2 : Fin (n+1) → ℝ)) := by
    funext p; show _ = H p.1.1 (lst (Fin.cons p.1.2 p.2) (Fin.cons e x)); rw [lst_cons]
  show Measurable fun p : (Z × ℝ) × (Fin n → ℝ) => H p.1.1 ((p.1.2, e) :: lst p.2 x)
  rw [h2]; exact h1
lemma Gd.fix {Z : Type} [MeasurableSpace Z] {H : Z → List (ℝ × It) → ℝ} (h : Gd H) (s : ℝ) (e : It) : Gd fun z l => H z ((s, e) :: l) := fun n x =>
  (h.cons e n x).comp (f := fun p : Z × (Fin n → ℝ) => ((p.1, s), p.2)) (by fun_prop)
lemma Gd.ins (s : ℝ) (e : It) : ∀ (n : ℕ) {Z : Type} [MeasurableSpace Z] {H : Z → List (ℝ × It) → ℝ}, Gd H → ∀ x : Fin n → It, Measurable fun p : Z × (Fin n → ℝ) => H p.1 (ins s e (lst p.2 x))
  | 0, Z, _, H, h, x => (h.fix s e 0 x)
  | n+1, Z, _, H, h, x => by
    have e1 : (fun p : Z × (Fin (n+1) → ℝ) => H p.1 (FH.PD.ins s e (lst p.2 x))) = fun p => if p.2 0 < s then H p.1 ((p.2 0, x 0) :: FH.PD.ins s e (lst (Fin.tail p.2) (Fin.tail x))) else H p.1 ((s, e) :: lst p.2 x) := by
      funext p; rw [lst_c, FH.PD.ins]; split_ifs <;> rfl
    rw [e1]
    refine Measurable.ite (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const) ?_ (h.fix s e (n+1) x)
    exact (Gd.ins s e n (h.cons (x 0)) (Fin.tail x)).comp tail_m
lemma Gd.mrg {Z : Type} [MeasurableSpace Z] : ∀ (M : ℕ) {H : Z → List (ℝ × It) → ℝ} (h : Gd H) (u : Fin M → ℝ) (x : Fin M → It), Gd fun z l => H z (mrg l M u x)
  | 0, H, h, _, _ => h
  | M+1, H, h, u, x => Gd.mrg M (H := fun z l => H z (FH.PD.ins (u (Fin.last M)) (x (Fin.last M)) l)) (fun n y => Gd.ins _ _ n h y) (Fin.init u) (Fin.init x)
lemma Gd.go (T : ℝ) (β : K) : ∀ (n : ℕ) (x : Fin n → It) (α : K), Measurable fun p : ℝ × (Fin n → ℝ) => go F C a (lst p.2 x) p.1 α T β
  | 0, x, α => by
    show Measurable fun p : ℝ × (Fin 0 → ℝ) => if α = β then Real.exp (-((T - p.1) * a α)) else 0
    split_ifs <;> fun_prop
  | n+1, x, α => by
    have e1 : (fun p : ℝ × (Fin (n+1) → ℝ) => FH.PD.go F C a (lst p.2 x) p.1 α T β) = fun p => Real.exp (-((p.2 0 - p.1) * a α)) * C (x 0) * (F (x 0) α).elim 0 fun α' => FH.PD.go F C a (lst (Fin.tail p.2) (Fin.tail x)) (p.2 0) α' T β := by
      funext p; rw [lst_c, FH.PD.go]
    rw [e1]; refine Measurable.mul (by fun_prop) ?_
    cases F (x 0) α with
    | none => exact measurable_const
    | some γ => exact (Gd.go T β n (Fin.tail x) γ).comp (f := fun p : ℝ × (Fin (n+1) → ℝ) => (p.2 0, (Fin.tail p.2 : Fin n → ℝ))) (((measurable_pi_apply 0).comp measurable_snd).prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd))
/-! ### ports -/
/-- real propagator -/
def Vr (B : Matrix K K ℂ) (t : ℝ) (β α : K) : ℝ := (FH.HX.Pm.E ((t:ℂ) • (-(Matrix.diagonal fun k => (a k : ℂ)) + B)) β α).re
/-- ordered product with ports -/
def chV (V : ℝ → K → K → ℝ) : (M : ℕ) → (Fin M → ℝ) → (Fin M → It) → ℝ → K → K → ℝ
  | 0, _, _, t, β, α => V t β α
  | M+1, u, x, t, β, α => ∑ δ, chV V M (Fin.init u) (Fin.init x) (u (Fin.last M)) δ α * (C (x (Fin.last M)) * (F (x (Fin.last M)) δ).elim 0 fun γ => V (t - u (Fin.last M)) β γ)
lemma chV_nn {V : ℝ → K → K → ℝ} (hC : ∀ x, 0 ≤ C x) (hV : ∀ t, 0 ≤ t → ∀ β α, 0 ≤ V t β α) : ∀ (M : ℕ) (u : Fin M → ℝ) (x : Fin M → It) (t : ℝ), 0 ≤ t → u ∈ Simp M t → ∀ β α, 0 ≤ chV F C V M u x t β α
  | 0, u, x, t, ht, _, β, α => hV t ht β α
  | M+1, u, x, t, ht, hu, β, α => by
    have hl := hu.1 (Fin.last M)
    refine Finset.sum_nonneg fun δ _ => mul_nonneg (chV_nn hC hV M _ _ _ hl.1.le ⟨fun i => ⟨(hu.1 i.castSucc).1, hu.2 (Fin.castSucc_lt_last i)⟩, fun i j h => hu.2 (Fin.castSucc_lt_castSucc_iff.2 h)⟩ δ α) (mul_nonneg (hC _) ?_)
    cases F (x (Fin.last M)) δ with
    | none => exact le_rfl
    | some γ => exact hV _ (by linarith [hl.2]) _ _
variable (i : Ev → It)
/-- **evolution with ports as an integral over free events** -/
theorem path_ports (hC : ∀ x, 0 ≤ C x) : ∀ (M : ℕ) (u : Fin M → ℝ) (x : Fin M → It) (t : ℝ), 0 ≤ t → u ∈ Simp M t → ∀ β α,
    ENNReal.ofReal (chV F C (Vr a (evB (fun e => F (i e)) fun e => C (i e))) M u x t β α) = PM t fun l => ENNReal.ofReal (go F C a (mrg (inj i l) M u x) 0 α t β) := by
  have base : ∀ (t : ℝ), 0 ≤ t → ∀ β α, ENNReal.ofReal (Vr a (evB (fun e => F (i e)) fun e => C (i e)) t β α) = PM t fun l => ENNReal.ofReal (go F C a (inj i l) 0 α t β) := fun t ht β α => by
    unfold Vr; rw [dyson_ev a (fun e => F (i e)) (fun e => C (i e)) (fun e => hC _) ht β α]
    unfold PM; refine tsum_congr fun n => Finset.sum_congr rfl fun ev _ => lintegral_congr fun u => ?_
    dsimp only; rw [go_inj, go_lst]; split_ifs; exacts [rfl, ENNReal.ofReal_zero.symm]
  have hVn : ∀ t, 0 ≤ t → ∀ β α, 0 ≤ Vr a (evB (fun e => F (i e)) fun e => C (i e)) t β α := fun t ht β α => by
    obtain ⟨X, hX⟩ := isExp_exists (-(Matrix.diagonal fun k => (a k : ℂ)) + evB (fun e => F (i e)) fun e => C (i e)) t
    have e0 : FH.HX.Pm.E ((t:ℂ) • (-(Matrix.diagonal fun k => (a k : ℂ)) + evB (fun e => F (i e)) fun e => C (i e))) β α = X β α := by rw [isExp_eq hX β α]; rfl
    unfold Vr; rw [e0]
    refine (kernel_nonneg _ _ (fun β γ => ⟨?_, Complex.ofReal_im _⟩) ht hX β α).1
    rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun e _ => by split_ifs; exacts [hC _, le_rfl]
  have lsi : ∀ {n : ℕ} (u : Fin n → ℝ) (ev : Fin n → Ev), inj i (lst u ev) = lst u (fun k => i (ev k)) := fun u ev => by unfold inj lst; rw [List.map_ofFn]; rfl
  intro M; induction M with
  | zero => intro u x t ht _ β α; exact base t ht β α
  | succ M ih =>
    intro u x t ht hu β α
    set s := u (Fin.last M) with hs
    have hl := hu.1 (Fin.last M)
    have hu' : (Fin.init u : Fin M → ℝ) ∈ Simp M s := ⟨fun i => ⟨(hu.1 i.castSucc).1, hu.2 (Fin.castSucc_lt_last i)⟩, fun i j h => hu.2 (Fin.castSucc_lt_castSucc_iff.2 h)⟩
    have good : ∀ (M : ℕ) (u : Fin M → ℝ) (x : Fin M → It) (t0 : ℝ) (α : K) (T : ℝ) (β : K), LM fun l : List (ℝ × Ev) => ENNReal.ofReal (go F C a (mrg (inj i l) M u x) t0 α T β) := fun M u x t0 α T β n ev => by
      have h := Gd.mrg M (Z := ℝ) (H := fun z l => go F C a l z α T β) (fun n y => Gd.go F C a T β n y α) u x n (fun k => i (ev k))
      have h' := h.comp (measurable_const.prodMk measurable_id : Measurable fun u : Fin n → ℝ => (t0, u))
      refine ENNReal.measurable_ofReal.comp ?_
      simp only [lsi]; exact h'
    rw [PM_split (good _ _ _ _ _ _ _) hl.1.le hl.2.le]
    -- left side
    have nn := fun δ => chV_nn F C hC hVn M (Fin.init u) (Fin.init x) s hl.1.le hu' δ α
    have L : ENNReal.ofReal (chV F C (Vr a (evB (fun e => F (i e)) fun e => C (i e))) (M+1) u x t β α) = ∑ δ, (PM s fun l => ENNReal.ofReal (go F C a (mrg (inj i l) M (Fin.init u) (Fin.init x)) 0 α s δ)) *
        (ENNReal.ofReal (C (x (Fin.last M))) * (F (x (Fin.last M)) δ).elim 0 fun γ => PM (t - s) fun l => ENNReal.ofReal (go F C a (inj i l) 0 γ (t - s) β)) := by
      show ENNReal.ofReal (∑ δ, _) = _
      have n2 : ∀ δ, 0 ≤ C (x (Fin.last M)) * (F (x (Fin.last M)) δ).elim 0 fun γ => Vr a (evB (fun e => F (i e)) fun e => C (i e)) (t - s) β γ := fun δ => mul_nonneg (hC _) (by
        cases F (x (Fin.last M)) δ with
        | none => exact le_rfl
        | some γ => exact hVn _ (by linarith [hl.2]) _ _)
      rw [ENNReal.ofReal_sum_of_nonneg fun δ _ => mul_nonneg (nn δ) (n2 δ)]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [ENNReal.ofReal_mul (nn δ), ENNReal.ofReal_mul (hC _), ih (Fin.init u) (Fin.init x) s hl.1.le hu' δ α]; congr 2
      cases F (x (Fin.last M)) δ with
      | none => exact ENNReal.ofReal_zero
      | some γ => exact base _ (by linarith [hl.2]) _ _
    rw [L]
    -- right side
    have R : ∀ (p q : ℕ) (e : Fin p → Ev) (e' : Fin q → Ev) (v : Fin p → ℝ) (w : Fin q → ℝ), v ∈ Simp p s → w ∈ Simp q (t - s) →
        ENNReal.ofReal (go F C a (mrg (inj i (lst v e ++ sh s (lst w e'))) (M+1) u x) 0 α t β) = ∑ δ, ENNReal.ofReal (go F C a (mrg (inj i (lst v e)) M (Fin.init u) (Fin.init x)) 0 α s δ) *
          (ENNReal.ofReal (C (x (Fin.last M))) * (F (x (Fin.last M)) δ).elim 0 fun γ => ENNReal.ofReal (go F C a (inj i (lst w e')) 0 γ (t - s) β)) := fun p q e e' v w hv hw => by
      have e1 : mrg (inj i (lst v e ++ sh s (lst w e'))) (M+1) u x = mrg (inj i (lst v e)) M (Fin.init u) (Fin.init x) ++ (s, x (Fin.last M)) :: sh s (inj i (lst w e')) := by
        have a1 : inj i (lst v e ++ sh s (lst w e')) = inj i (lst v e) ++ sh s (inj i (lst w e')) := by unfold inj sh; rw [List.map_append, List.map_map, List.map_map]; rfl
        have big : ∀ b ∈ sh s (inj i (lst w e')), s ≤ b.1 := fun b hb => by
          rw [lsi, ← lst_sh] at hb; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb; have := (hw.1 j).1; show s ≤ s + w j; linarith
        have small : ∀ b ∈ mrg (inj i (lst v e)) M (Fin.init u) (Fin.init x), b.1 < s := fun b hb => by
          rcases List.mem_append.1 ((mrg_perm _ M _ _).mem_iff.1 hb) with h | h
          · rw [lsi] at h; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact (hv.1 j).2
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact (hu'.1 j).2
        rw [a1, mrg, mrg_app M (Fin.init u) (Fin.init x) fun b hb j => ((hu'.1 j).2.le.trans (big b hb)), ins_app big, ins_end small, List.append_assoc]; rfl
      rw [e1, go_app]
      have gn := go_nn F C a hC
      have n2 : ∀ δ, 0 ≤ C (x (Fin.last M)) * (F (x (Fin.last M)) δ).elim 0 fun γ' => go F C a (sh s (inj i (lst w e'))) s γ' t β := fun δ => mul_nonneg (hC _) (by
        cases F (x (Fin.last M)) δ with
        | none => exact le_rfl
        | some γ => exact gn _ _ _ _ _)
      rw [ENNReal.ofReal_sum_of_nonneg fun δ _ => mul_nonneg (gn _ _ _ _ _) (n2 δ)]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [ENNReal.ofReal_mul (gn _ _ _ _ _), ENNReal.ofReal_mul (hC _)]; congr 2
      cases F (x (Fin.last M)) δ with
      | none => exact ENNReal.ofReal_zero
      | some γ =>
        have := go_sh F C a s (t - s) β (inj i (lst w e')) 0 γ
        rw [add_zero, add_sub_cancel] at this; exact congrArg ENNReal.ofReal this
    have mz : ∀ δ, LM fun l : List (ℝ × Ev) => ENNReal.ofReal (go F C a (mrg (inj i l) M (Fin.init u) (Fin.init x)) 0 α s δ) := fun δ => good _ _ _ _ _ _ _
    have mw : ∀ γ, LM fun l : List (ℝ × Ev) => ENNReal.ofReal (go F C a (inj i l) 0 γ (t - s) β) := fun γ => good 0 Fin.elim0 Fin.elim0 _ _ _ _
    -- linearity of PM
    have P1 : ∀ (T : ℝ) (c : K → ℝ≥0∞) (h : K → List (ℝ × Ev) → ℝ≥0∞), (∀ δ, LM (h δ)) → (∑ δ, PM T (h δ) * c δ) = PM T fun l => ∑ δ, h δ l * c δ := fun T c h hh => by
      unfold PM; simp only [← ENNReal.tsum_mul_right, Finset.sum_mul]
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine tsum_congr fun n => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ev _ => ?_
      rw [lintegral_finset_sum _ fun δ _ => (hh δ n ev).mul_const _]
      exact Finset.sum_congr rfl fun δ _ => (lintegral_mul_const _ (hh δ n ev)).symm
    rw [P1 s _ _ mz]
    refine tsum_congr fun p => Finset.sum_congr rfl fun e _ => setLIntegral_congr_fun (simp_meas _ _) fun v hv => ?_
    dsimp only
    have P2 : ∀ c : K → ℝ≥0∞, (∑ δ, c δ * (ENNReal.ofReal (C (x (Fin.last M))) * (F (x (Fin.last M)) δ).elim 0 fun γ => PM (t - s) fun l => ENNReal.ofReal (go F C a (inj i l) 0 γ (t - s) β))) =
        PM (t - s) fun l => ∑ δ, c δ * (ENNReal.ofReal (C (x (Fin.last M))) * (F (x (Fin.last M)) δ).elim 0 fun γ => ENNReal.ofReal (go F C a (inj i l) 0 γ (t - s) β)) := fun c => by
      have q := P1 (t - s) (fun δ => c δ * ENNReal.ofReal (C (x (Fin.last M)))) (fun δ l => (F (x (Fin.last M)) δ).elim 0 fun γ => ENNReal.ofReal (go F C a (inj i l) 0 γ (t - s) β)) fun δ => LM_el _ mw
      refine Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) (q.trans ?_)
      · rw [← mul_assoc, mul_comm]; congr 1; exact (PM_el _ _ _).symm
      · congr 1; funext l; exact Finset.sum_congr rfl fun δ _ => (mul_comm _ _).trans (mul_assoc _ _ _)
    rw [P2]
    refine tsum_congr fun q => Finset.sum_congr rfl fun e' _ => setLIntegral_congr_fun (simp_meas _ _) fun w hw => ?_
    exact (R p q e e' v w hv hw).symm
end go
end FH.PD
#print axioms FH.PD.path_ports
