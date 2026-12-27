/-
FH.W16_Lab. The letters of the model as partial functions on the labels, and the weight of a merged list: ordinary weight (`PD.go`) times
the signed weight of the vertices (`rv`), which is `swF` at the field `turn 1` for a valid configuration. No axioms, no `sorry`.
-/
import FH.W16_Run
import FH.W16_Meet
import FH.PE_Sgn
open MeasureTheory Matrix FH.AR FH.HI FH.PA FH.PB FH.PD FH.PE FH.C86Z FH.C86Z.Physical FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
section gen
variable {K It : Type} [Fintype K] (F : It → K → Option K)
/-- every step applies -/
def okL : List (ℝ × It) → K → Prop
  | [], _ => True
  | (_, x) :: l, α => ∃ γ, F x α = some γ ∧ okL l γ
/-- final state -/
def fin : List (ℝ × It) → K → K
  | [], α => α
  | (_, x) :: l, α => fin l ((F x α).getD α)
variable {F}
lemma go_ok [DecidableEq K] (C : It → ℝ) (a : K → ℝ) (T : ℝ) (β : K) : ∀ (l : List (ℝ × It)) (t0 : ℝ) (α : K), go F C a l t0 α T β ≠ 0 → okL F l α ∧ fin F l α = β
  | [], t0, α, h => by
    unfold go at h; by_cases e : α = β
    · exact ⟨trivial, e⟩
    · rw [if_neg e] at h; exact absurd rfl h
  | (s, x) :: l, t0, α, h => by
    unfold go at h
    have h := right_ne_zero_of_mul h
    cases e : F x α with
    | none => rw [e] at h; exact absurd rfl h
    | some γ =>
      rw [e] at h
      obtain ⟨h1, h2⟩ := go_ok C a T β l s γ h
      exact ⟨⟨γ, e, h1⟩, by show fin F l ((F x α).getD α) = β; rw [e]; exact h2⟩
end gen
section model
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d]
local notation "𝐘" => Ysy b ε hor d
/-- entry of a vertex, times D.τ -/
def amp (v : (𝐘).V) : ℂ := (D.τ : ℂ) * sit b (FHG.tor d) (v.1.mat D ε hor) v.2.2 v.2.1
/-- weight of a vertex when the failed labels are η -/
def vw (v : (𝐘).V) (η : St 𝐘) : ℂ := if Off (Y := 𝐘) v then AR.sg (sgE (Y := 𝐘) v η) * amp b ε hor d v else 0
def mW : Itm b ε hor d → (Sl d → b.Λ) → ℂ
  | .inl e => fun _ => (rt P 0 FHG.Fld.zero e.1 : ℂ)
  | .inr v => fun α => vw b ε hor d v (mk (Y := 𝐘) α)
theorem matW_run (hD : D.Good) (x : Itm b ε hor d) (γ α : Sl d → b.Λ) :
    matW b ε P hor d x γ α = if Fst b ε hor x α = some γ then mW b ε P hor d x α else 0 := by
  cases x with
  | inl e => rfl
  | inr v =>
    show (if W14.vtx b ε hor d v.1 γ α = v then (D.τ : ℂ) * sit b (FHG.tor d) (v.1.mat D ε hor) γ α else 0) = if stV b ε hor v α = some γ then vw b ε hor d v (mk (Y := 𝐘) α) else 0
    have A6 := FH.PC.A6S_of hD b ε hor d v.1 γ α
    by_cases h : W14.vtx b ε hor d v.1 γ α = v
    · have h1 : FH.PB.onX b d (v.1.X D) α = v.2.1 := congrArg (fun w : (𝐘).V => w.2.1) h
      have h2 : FH.PB.onX b d (v.1.X D) γ = v.2.2 := congrArg (fun w : (𝐘).V => w.2.2) h
      have o : Off (Y := 𝐘) v := fun x hx => ⟨by rw [← h1]; exact if_neg hx, by rw [← h2]; exact if_neg hx⟩
      have a1 : ∀ x ∈ (𝐘).X v.1, α x = v.2.1 x := fun x hx => by rw [← h1]; exact (if_pos hx).symm
      have a2 : ∀ x ∈ (𝐘).X v.1, γ x = v.2.2 x := fun x hx => by rw [← h2]; exact (if_pos hx).symm
      rw [if_pos h, A6]
      by_cases k : ∀ x, x ∉ v.1.X D → γ x = α x
      · have st : stV b ε hor v α = some γ := by
          unfold stV; rw [if_pos a1]; congr 1; funext x
          by_cases hx : x ∈ (𝐘).X v.1
          · rw [if_pos hx, a2 x hx]
          · rw [if_neg hx]; exact (k x hx).symm
        rw [if_pos k, if_pos st]; unfold vw; rw [if_pos o, h1, h2]
        have sgn : sig19 b ε hor d (v.1.X D) γ α = sgE (Y := 𝐘) v (mk (Y := 𝐘) α) := by
          unfold sig19 sgE
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [a1 x hx, a2 x hx]; congr 1
          exact Finset.sum_congr rfl fun z _ => (mask_par (Y := 𝐘) (α z)).symm
        rw [sgn]; unfold amp; ring
      · rw [if_neg k, mul_zero, if_neg]
        intro st; apply k; intro x hx
        unfold stV at st; rw [if_pos a1] at st
        have := congrFun (Option.some.inj st) x; rw [← this]; exact if_neg hx
    · rw [if_neg h]; symm
      by_cases st : stV b ε hor v α = some γ
      · rw [if_pos st]; unfold vw
        refine if_neg fun o => h ?_
        unfold stV at st
        have c : ∀ x ∈ (𝐘).X v.1, α x = v.2.1 x := by by_contra c; rw [if_neg c] at st; cases st
        rw [if_pos c] at st
        have st := Option.some.inj st
        refine Prod.ext rfl (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
        · show (if x ∈ v.1.X D then α x else b.lab .e) = v.2.1 x
          split_ifs with hx
          · exact c x hx
          · exact ((o x hx).1).symm
        · show (if x ∈ v.1.X D then γ x else b.lab .e) = v.2.2 x
          split_ifs with hx
          · rw [← st]; exact if_pos hx
          · exact ((o x hx).2).symm
      · exact if_neg st
/-! ## vertices of a list -/
def vs (L : List (ℝ × Itm b ε hor d)) : List (ℝ × (𝐘).V) := L.filterMap fun p => p.2.elim (fun _ => none) fun v => some (p.1, v)
lemma vs_l (s e L) : vs b ε hor d ((s, .inl e) :: L) = vs b ε hor d L := rfl
lemma vs_r (s v L) : vs b ε hor d ((s, .inr v) :: L) = (s, v) :: vs b ε hor d L := rfl
/-- signed weight of a list of vertices -/
def rv (T : ℝ) : List (ℝ × (𝐘).V) → ℝ → St 𝐘 → ℂ
  | [], t0, η => Complex.exp (-(((T - t0) * rf b ε d P.μ FHG.Fld.zero η : ℝ) : ℂ))
  | (s, v) :: L, t0, η => Complex.exp (-(((s - t0) * rf b ε d P.μ FHG.Fld.zero η : ℝ) : ℂ)) * vw b ε hor d v η * rv T L s (upY v η)
lemma rv_sh (T s : ℝ) (L t0 η) : rv b ε P hor d T L t0 η = Complex.exp (-(((s - t0) * rf b ε d P.μ FHG.Fld.zero η : ℝ) : ℂ)) * rv b ε P hor d T L s η := by
  cases L with
  | nil => unfold rv; rw [← Complex.exp_add]; congr 1; push_cast; ring
  | cons p L => obtain ⟨r, v⟩ := p; unfold rv; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
lemma mk_free {e : EvT d} {α δ : Sl d → b.Λ} (h : stL b (Sum.inl e : Ac d) α = some δ) : mk (Y := 𝐘) δ = mk (Y := 𝐘) α := by
  unfold stL at h
  have c : ∀ (x : Pl d) p, tu (Sum.inl e : Ac d) x = some p → b.succ (α x) = true ∧ b.prox (α x) = p.1 := by by_contra c; rw [if_neg c] at h; cases h
  rw [if_pos c] at h
  rw [← Option.some.inj h]; funext x
  show mask (Y := 𝐘) ((tu (Sum.inl e : Ac d) (x : Pl d)).elim (α x) fun p => b.lab p.2) = mask (Y := 𝐘) (α x)
  cases hx : tu (Sum.inl e : Ac d) x with
  | none => rfl
  | some p => exact ((msk_n b ε hor (d := d)).2 (succ_lab b _)).trans ((msk_n b ε hor (d := d)).2 (c x p hx).1).symm
lemma mk_vert {v : (𝐘).V} {α δ : Sl d → b.Λ} (h : stV b ε hor v α = some δ) : (∀ x ∈ (𝐘).X v.1, α x = v.2.1 x) ∧ mk (Y := 𝐘) δ = upY v (mk (Y := 𝐘) α) := by
  unfold stV at h
  have c : ∀ x ∈ (𝐘).X v.1, α x = v.2.1 x := by by_contra c; rw [if_neg c] at h; cases h
  rw [if_pos c] at h
  refine ⟨c, ?_⟩
  rw [← Option.some.inj h]; funext x
  show mask (Y := 𝐘) (if x ∈ (𝐘).X v.1 then v.2.2 x else α x) = if x ∈ (𝐘).X v.1 then _ else _
  split_ifs <;> rfl
/-- **ordinary weight times signed weight** -/
theorem gz_go (T : ℝ) (β : Sl d → b.Λ) : ∀ (L : List (ℝ × Itm b ε hor d)) (t0 : ℝ) (α : Sl d → b.Λ),
    gz (Fst b ε hor) (mW b ε P hor d) (diW b ε P hor d) L t0 α T β =
      ((go (Fst b ε hor) (Cst b ε hor P 0 FHG.Fld.zero) (aL b P.μ FHG.Fld.zero) L t0 α T β : ℝ) : ℂ) * rv b ε P hor d T (vs b ε hor d L) t0 (mk (Y := 𝐘) α)
  | [], t0, α => by
    rw [gz, go]; show _ = _ * Complex.exp _
    split_ifs
    · rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; unfold diW; push_cast; ring
    · simp
  | (s, .inl e) :: L, t0, α => by
    rw [vs_l, gz, go, rv_sh b ε P hor d T s]
    show Complex.exp _ * (rt P 0 FHG.Fld.zero e.1 : ℂ) * (stL b (Sum.inl e : Ac d) α).elim 0 _ = ((_ * rt P 0 FHG.Fld.zero e.1 * (stL b (Sum.inl e : Ac d) α).elim 0 _ : ℝ) : ℂ) * _
    cases h : stL b (Sum.inl e : Ac d) α with
    | none => simp
    | some δ =>
      show _ * gz _ _ _ L s δ T β = ((_ * go _ _ _ L s δ T β : ℝ) : ℂ) * _
      rw [gz_go T β L s δ, mk_free b ε hor d h]
      have ex : Complex.exp (-(((s - t0) * diW b ε P hor d α : ℝ) : ℂ)) = (Real.exp (-((s - t0) * aL b P.μ FHG.Fld.zero α)) : ℂ) * Complex.exp (-(((s - t0) * rf b ε d P.μ FHG.Fld.zero (mk (Y := 𝐘) α) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; unfold diW; push_cast; ring
      rw [ex]; push_cast; ring
  | (s, .inr v) :: L, t0, α => by
    rw [vs_r, gz, go, rv]
    show Complex.exp _ * vw b ε hor d v (mk (Y := 𝐘) α) * (stV b ε hor v α).elim 0 _ = ((_ * 1 * (stV b ε hor v α).elim 0 _ : ℝ) : ℂ) * _
    cases h : stV b ε hor v α with
    | none => simp
    | some δ =>
      show _ * gz _ _ _ L s δ T β = ((_ * go _ _ _ L s δ T β : ℝ) : ℂ) * _
      rw [gz_go T β L s δ, (mk_vert b ε hor d h).2]
      have ex : Complex.exp (-(((s - t0) * diW b ε P hor d α : ℝ) : ℂ)) = (Real.exp (-((s - t0) * aL b P.μ FHG.Fld.zero α)) : ℂ) * Complex.exp (-(((s - t0) * rf b ε d P.μ FHG.Fld.zero (mk (Y := 𝐘) α) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; unfold diW; push_cast; ring
      rw [ex]; push_cast; ring
/-- a run fits the failed labels -/
lemma ok_VL : ∀ (L : List (ℝ × Itm b ε hor d)) (α : Sl d → b.Λ), okL (Fst b ε hor) L α →
    VL (Y := 𝐘) (vs b ε hor d L) (mk (Y := 𝐘) α) ∧ srn (Y := 𝐘) (vs b ε hor d L) (mk (Y := 𝐘) α) = mk (Y := 𝐘) (fin (Fst b ε hor) L α)
  | [], α, _ => ⟨trivial, rfl⟩
  | (s, .inl e) :: L, α, ⟨γ, h, k⟩ => by
    have i := ok_VL L γ k
    rw [vs_l]; rw [mk_free b ε hor d h] at i
    refine ⟨i.1, i.2.trans ?_⟩
    show _ = mk (Y := 𝐘) (fin _ L ((Fst b ε hor (.inl e) α).getD α)); rw [h]; rfl
  | (s, .inr v) :: L, α, ⟨γ, h, k⟩ => by
    have i := ok_VL L γ k
    obtain ⟨c, m⟩ := mk_vert b ε hor d h
    rw [vs_r]; rw [m] at i
    refine ⟨⟨fun x hx => congrArg (mask (Y := 𝐘)) (c x hx), i.1⟩, i.2.trans ?_⟩
    show _ = mk (Y := 𝐘) (fin _ L ((Fst b ε hor (.inr v) α).getD α)); rw [h]; rfl
/-! ## the signed weight -/
lemma stR_ii (F : St 𝐘 → ℝ) (L : List (ℝ × (𝐘).V)) (hL : L.Pairwise fun a c => a.1 < c.1) (η : St 𝐘) (a c : ℝ) : IntervalIntegrable (fun t => F (stR L η t)) volume a c := by
  have m : StrictMono fun k : Fin L.length => (L.get k).1 := fun i j h => List.pairwise_iff_get.1 hL i j h
  have := FH.PC.A8.nf_ii (Y := 𝐘) (fun k : Fin L.length => (L.get k).2) η (fun k => (L.get k).1) F a c
  refine this.congr fun t _ => ?_
  dsimp only
  rw [(stk_R (Y := 𝐘) (fun k : Fin L.length => (L.get k).2) (fun k => (L.get k).1) η m).1 t]
  congr 2; exact List.ofFn_get L
theorem rv_eq (T : ℝ) : ∀ (L : List (ℝ × (𝐘).V)) (t0 : ℝ) (η : St 𝐘), (L.Pairwise fun a c => a.1 < c.1) → (∀ a ∈ L, t0 ≤ a.1 ∧ a.1 ≤ T) → t0 ≤ T → (∀ a ∈ L, Off (Y := 𝐘) a.2) →
    rv b ε P hor d T L t0 η = AR.sg (sgR (Y := 𝐘) L η) * (L.map fun p => amp b ε hor d p.2).prod * Complex.exp (-((∫ t in t0..T, rf b ε d P.μ FHG.Fld.zero (stR (Y := 𝐘) L η t) : ℝ) : ℂ))
  | [], t0, η, _, _, _, _ => by
    have : (∫ t in t0..T, rf b ε d P.μ FHG.Fld.zero (stR (Y := 𝐘) [] η t)) = (T - t0) * rf b ε d P.μ FHG.Fld.zero η := by
      show (∫ t in t0..T, rf b ε d P.μ FHG.Fld.zero η) = _; rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [this]; show Complex.exp _ = AR.sg 0 * 1 * _; unfold AR.sg; simp
  | (s, v) :: L, t0, η, hp, ht, h0, ho => by
    have h1 := ht _ (List.mem_cons_self ..)
    have hp' := List.pairwise_cons.1 hp
    have ih := rv_eq T L s (upY v η) hp'.2 (fun a ha => ⟨(hp'.1 a ha).le, (ht a (List.mem_cons_of_mem _ ha)).2⟩) h1.2 fun a ha => ho a (List.mem_cons_of_mem _ ha)
    have I : (∫ t in t0..T, rf b ε d P.μ FHG.Fld.zero (stR (Y := 𝐘) ((s, v) :: L) η t)) = (s - t0) * rf b ε d P.μ FHG.Fld.zero η + ∫ t in s..T, rf b ε d P.μ FHG.Fld.zero (stR (Y := 𝐘) L (upY v η) t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (stR_ii b ε hor d _ _ hp η _ _) (stR_ii b ε hor d _ _ hp η _ _)]
      congr 1
      · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        refine intervalIntegral.integral_congr_ae ?_
        have : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff]
        filter_upwards [this] with t hn hm
        rw [Set.uIoc_of_le h1.1] at hm
        have : ¬ s ≤ t := fun q => hn (le_antisymm hm.2 q)
        show rf b ε d P.μ FHG.Fld.zero (if s ≤ t then _ else _) = _; rw [if_neg this]
      · refine intervalIntegral.integral_congr fun t hm => ?_
        rw [Set.uIcc_of_le h1.2] at hm
        show rf b ε d P.μ FHG.Fld.zero (if s ≤ t then _ else _) = _; rw [if_pos hm.1]
    rw [rv, ih, I]; unfold vw; rw [if_pos (ho _ (List.mem_cons_self ..))]
    show _ = AR.sg (sgE (Y := 𝐘) v η + sgR (Y := 𝐘) L (upY v η)) * ((((s, v) :: L).map fun p => amp b ε hor d p.2).prod) * _
    rw [sg_z, List.map_cons, List.prod_cons, Complex.ofReal_add, neg_add, Complex.exp_add]; ring
lemma rv_off (T : ℝ) : ∀ (L : List (ℝ × (𝐘).V)) (t0 : ℝ) (η : St 𝐘), (∃ a ∈ L, ¬ Off (Y := 𝐘) a.2) → rv b ε P hor d T L t0 η = 0
  | [], _, _, h => by obtain ⟨a, h, _⟩ := h; cases h
  | (s, v) :: L, t0, η, ⟨a, h, k⟩ => by
    rw [rv]
    rcases List.mem_cons.1 h with rfl | h
    · unfold vw; rw [if_neg k]; ring
    · rw [rv_off T L s _ ⟨a, h, k⟩, mul_zero]
/-- **for a valid configuration it is `swF` with unit skew factor** -/
theorem rv_sw (J : ℕ) [NeZero J] (hτ : P.τ = D.τ) {ω : (𝐘).Ω} (v : Valid true ω) (hω : ω.2 ∈ Simp ω.1.1 J) :
    rv b ε P hor d J (cf ω) 0 ω.1.2.2 = swF b ε P hor d J (turn 1) ω := by
  have ho : ∀ a ∈ cf ω, Off (Y := 𝐘) a.2 := ((val_iff hω.2).1 v).off
  rw [rv_eq b ε P hor d J (cf ω) 0 ω.1.2.2 (List.pairwise_ofFn.2 fun i j h => hω.2 h) (fun a ha => by obtain ⟨k, rfl⟩ := mem_cf.1 ha; exact ⟨(hω.1 k).1.le, (hω.1 k).2.le⟩) (Nat.cast_nonneg J) ho]
  simp only [← stt_R hω.2]
  have de := dec_exp b ε hor d P J hτ FHG.Fld.zero ω v
  have z1 : FH.W.cx FHG.Fld.zero 2 = turn 1 2 := by simp [FH.W.cx, FHG.Fld.zero, turn]
  rw [z1, Complex.ofReal_exp, Complex.ofReal_neg] at de
  rw [de]; unfold swF
  congr 1
  rw [Finset.prod_mul_distrib, ← sg_sum, sgnv_R]; congr 1
  unfold cf; rw [List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun k _ => ?_
  have f1 : Lt.fy (turn 1) (ω.1.2.1 k).1 = 1 := by unfold Lt.fy; simp [turn]
  show amp b ε hor d (ω.1.2.1 k) = _
  rw [f1, mul_one]; rfl
end model
end FH.W16
#print axioms FH.W16.matW_run
#print axioms FH.W16.gz_go
#print axioms FH.W16.rv_sw
