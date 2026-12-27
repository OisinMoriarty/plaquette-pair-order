/-
FH.PE_Sgn: **(4) the cross signs**, for any number of components. The exponent of (A19) of a vertex of component `c` against the failed labels of the whole is that against its own component plus `Σ_{j≠c} II Δ π^j`; the letters are even, so this is the change of `Σ_{i<j} II π^i π^j` (`FH.A.Hist.vertex_C`, the step of `A_7_signs`). Periodicity: the sum over the period is 0 (`sgn_fam`).
Then `sw_fam`: `swF` of the merged configuration is the product of the `swF` of the components; `W20_fam`: **(3)** `𝒲(ω₁,…,ω_n) = 𝒲(merged)`. No axioms, no `sorry`.
-/
import FH.PE_Ltr
import FH.PE_Msr
open MeasureTheory FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
open FH.A.Hist (II vertex_C)
open FH.PD (sgE)
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S} {N : ℕ}
/-- parities of the failed labels -/
def ϖ (σ : St Y) : S → ZMod 2 := fun x => (σ x).elim 0 Y.par
/-- change of the parities at a vertex -/
def Dl (v : Y.V) : S → ZMod 2 := fun x => if x ∈ Y.X v.1 then Y.par (v.2.2 x) + Y.par (v.2.1 x) else 0
def sgR : List (ℝ × Y.V) → St Y → ZMod 2
  | [], _ => 0
  | a :: L, σ => sgE a.2 σ + sgR L (upY a.2 σ)
/-- `Σ_{i<j} I_{ij}` -/
def Ic (b : Fin N → S → ZMod 2) : ZMod 2 := ∑ i, ∑ j, if i < j then II (b i) (b j) else 0
lemma II_add_l (a a' b : S → ZMod 2) : II (a + a') b = II a b + II a' b := by
  unfold II; simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [add_mul]
lemma II_add_r (a b b' : S → ZMod 2) : II a (b + b') = II a b + II a b' := by
  unfold II; simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [mul_add]
/-- one step of the potential -/
lemma Ic_step (b : Fin N → S → ZMod 2) (c : Fin N) (Δ : S → ZMod 2) (hd : ∀ i, i ≠ c → ∀ x, b i x * Δ x = 0) (he : ∑ x, Δ x = 0) :
    Ic (fun i => if c = i then b i + Δ else b i) = Ic b + ∑ j, if j = c then 0 else II Δ (b j) := by
  have e : ∀ i j : Fin N, (if i < j then II (if c = i then b i + Δ else b i) (if c = j then b j + Δ else b j) else 0) =
      (if i < j then II (b i) (b j) else 0) + ((if c = i then (if c < j then II Δ (b j) else 0) else 0) + (if c = j then (if i < c then II Δ (b i) else 0) else 0)) := fun i j => by
    by_cases h : i < j
    · rw [if_pos h, if_pos h]
      by_cases h1 : c = i
      · subst h1; rw [if_pos rfl, if_neg h.ne, if_pos rfl, if_pos h, if_neg h.ne, II_add_l, add_zero]
      · by_cases h2 : c = j
        · subst h2; rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl, if_pos h, II_add_r, vertex_C (b i) Δ (hd i h.ne) he, zero_add]
        · simp only [if_neg h1, if_neg h2, add_zero]
    · rw [if_neg h, if_neg h]
      by_cases h1 : c = i
      · subst h1; by_cases h2 : c = j
        · subst h2; simp
        · simp [h, h2]
      · by_cases h2 : c = j
        · subst h2; simp [h, h1]
        · simp [h1, h2]
  unfold Ic; simp only [e, Finset.sum_add_distrib]
  congr 1
  have a1 : ∑ i : Fin N, ∑ j : Fin N, (if c = i then (if c < j then II Δ (b j) else 0) else 0) = ∑ j, if c < j then II Δ (b j) else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have a2 : ∑ i : Fin N, ∑ j : Fin N, (if c = j then (if i < c then II Δ (b i) else 0) else 0) = ∑ i, if i < c then II Δ (b i) else 0 :=
    Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [a1, a2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy c j with h | h | h
  · rw [if_pos h, if_neg h.not_gt, if_neg h.ne', add_zero]
  · subst h; simp
  · rw [if_neg h.not_gt, if_pos h, if_neg h.ne, zero_add]
lemma mg_par {σ : St Y} {σs : Fin N → St Y} (m : Mg σ σs) (x : S) : ϖ σ x = ∑ i, ϖ (σs i) x := by
  unfold ϖ
  by_cases h : ∃ i, σs i x ≠ none
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i, ((m x).1 i hi).1]
    · intro j _ n; rw [((m x).1 i hi).2 j n]; rfl
    · intro c; exact absurd (Finset.mem_univ _) c
  · push_neg at h
    have : σ x = none := by by_contra c; obtain ⟨i, e⟩ := (m x).2 c; rw [h i] at e; exact c e.symm
    rw [this]; symm; exact Finset.sum_eq_zero fun i _ => by rw [h i]; rfl
lemma sgE_split {σ : St Y} {σs : Fin N → St Y} (m : Mg σ σs) {v : Y.V} {c : Fin N} (o : ∀ x ∈ Y.X v.1, ∀ j, j ≠ c → σs j x = none) :
    sgE v σ = sgE v (σs c) + ∑ j, if j = c then 0 else II (Dl v) (ϖ (σs j)) := by
  have e : sgE v σ = ∑ j, sgE v (σs j) := by
    unfold sgE; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun y _ => mg_par m y
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => if j = c then 0 else II (Dl v) (ϖ (σs j))) (Finset.mem_univ c)]
  simp only [if_true, zero_add]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have n := Finset.ne_of_mem_erase hj
  rw [if_neg n]; unfold sgE II Dl
  rw [← Finset.sum_subset (Finset.subset_univ (Y.X v.1)) fun x _ hx => by simp [hx]]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
  rw [if_pos hx]
  by_cases hy : y ∈ Y.X v.1
  · have : ϖ (σs j) y = 0 := by unfold ϖ; rw [o y hy j n]; rfl
    rw [if_neg (fun h => h.1 hy), this, mul_zero, ite_self]
  · by_cases l : y < x
    · rw [if_pos ⟨hy, l⟩, if_pos l]; rfl
    · rw [if_neg (fun h => l h.2), if_neg l]
theorem sg_run : ∀ (T : TL Y (Fin N)) (σ : St Y) (σs : Fin N → St Y), Gd T σ σs → VL (un T) σ → (∀ a ∈ T, ∑ x, Dl a.1.2 x = 0) →
    sgR (un T) σ + ∑ i, sgR (fi i T) (σs i) = Ic (fun i => ϖ (srn (fi i T) (σs i))) + Ic fun i => ϖ (σs i)
  | [], σ, σs, _, _, _ => by
    show (0 : ZMod 2) + ∑ i : Fin N, (0 : ZMod 2) = Ic (fun i => ϖ (σs i)) + Ic fun i => ϖ (σs i)
    rw [CharTwo.add_self_eq_zero, Finset.sum_const_zero, add_zero]
  | a :: T, σ, σs, g, v, he => by
    obtain ⟨m, o, g'⟩ := g
    have ih := sg_run T _ _ g' v.2 fun b hb => he b (List.mem_cons_of_mem _ hb)
    have e1 := sgE_split m (v := a.1.2) (c := a.2) o
    have hin : ∀ x ∈ Y.X a.1.2.1, σs a.2 x = mask (a.1.2.2.1 x) := fun x hx => by
      rw [← v.1 x hx]
      by_cases h : σs a.2 x = none
      · rw [h]; by_contra c; obtain ⟨i, e⟩ := (m x).2 (Ne.symm c)
        by_cases n : i = a.2
        · subst n; rw [h] at e; exact c e
        · rw [o x hx i n] at e; exact c e
      · exact ((m x).1 _ h).1
    have pu : ∀ i, ϖ (if a.2 = i then upY a.1.2 (σs i) else σs i) = if a.2 = i then ϖ (σs i) + Dl a.1.2 else ϖ (σs i) := fun i => by
      by_cases n : a.2 = i
      · subst n; rw [if_pos rfl, if_pos rfl]; funext x; unfold ϖ upY Dl; rw [Pi.add_apply]
        by_cases hx : x ∈ Y.X a.1.2.1
        · rw [if_pos hx, if_pos hx, hin x hx, FH.PD.mask_par, FH.PD.mask_par, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [if_neg hx, if_neg hx, add_zero]
      · rw [if_neg n, if_neg n]
    have st := Ic_step (fun i => ϖ (σs i)) a.2 (Dl a.1.2) (fun i n x => by
      unfold Dl; split_ifs with hx
      · have z : ϖ (σs i) x = 0 := by { unfold ϖ; rw [o x hx i n]; rfl }
        show ϖ (σs i) x * _ = 0; rw [z, zero_mul]
      · exact mul_zero _) (he a (List.mem_cons_self ..))
    simp only [pu] at ih; rw [st] at ih
    have s1 : ∑ i, sgR (fi i (a :: T)) (σs i) = sgE a.1.2 (σs a.2) + ∑ i, sgR (fi i T) (if a.2 = i then upY a.1.2 (σs i) else σs i) := by
      have : ∀ i, sgR (fi i (a :: T)) (σs i) = (if a.2 = i then sgE a.1.2 (σs i) else 0) + sgR (fi i T) (if a.2 = i then upY a.1.2 (σs i) else σs i) := fun i => by
        rw [fi_cons]; by_cases n : a.2 = i
        · rw [if_pos n, if_pos n, if_pos n]; rfl
        · rw [if_neg n, if_neg n, if_neg n, zero_add]
      simp only [this]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have s2 : (fun i => ϖ (srn (fi i (a :: T)) (σs i))) = fun i => ϖ (srn (fi i T) (if a.2 = i then upY a.1.2 (σs i) else σs i)) := funext fun i => by
      rw [fi_cons]; by_cases n : a.2 = i
      · rw [if_pos n, if_pos n]; rfl
      · rw [if_neg n, if_neg n]
    rw [s1, s2]
    show sgE a.1.2 σ + sgR (un T) (upY a.1.2 σ) + _ = _
    rw [e1]
    have t : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
    linear_combination ih + t (sgE a.1.2 (σs a.2)) + t (∑ j, if j = a.2 then 0 else II (Dl a.1.2) (ϖ (σs j)))
lemma sgR_sum : ∀ {n : ℕ} (v : Fin n → Y.V) (u : Fin n → ℝ) (η : St Y), ∑ k : Fin n, sgE (v k) (stk v η k) = sgR (List.ofFn fun k => (u k, v k)) η
  | 0, _, _, _ => rfl
  | n+1, v, u, η => by
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    show sgE (v 0) η + _ = sgE (v 0) η + _
    congr 1; rw [← sgR_sum (fun k : Fin n => v k.succ) (fun k => u k.succ) (upY (v 0) η)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (sgE (v k.succ)) (FH.PC.A8.stk_tail v η k)
lemma sgnv_R (ω : Y.Ω) : ∑ k, sgnv ω k = sgR (cf ω) ω.1.2.2 := sgR_sum ω.1.2.1 ω.2 ω.1.2.2
variable {nbr : S → S → Prop} {J : ℕ} {Z : Fin N → Finset (S × Fin J)}
/-- **(4)** all cross signs cancel -/
theorem sgn_fam (hJ : 0 < J) (hZ : Apt nbr Z) {ω : OQ Y N} (h : ω ∈ GG nbr Z) (he : ∀ k, ∑ x, Dl (ω.1.2.1 k).1 x = 0) : ∑ k, sgnv (be ω) k = ∑ i, ∑ k, sgnv (al ω i) k := by
  obtain ⟨b, r⟩ := be_mem hJ hZ h
  have V := ((val_iff b.1.2).1 b.2.1.1).inp
  rw [cf_be] at V
  have e := sg_run (Tq ω) _ _ r.gd V fun a ha => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha; exact he k
  simp only [r.per] at e; rw [CharTwo.add_self_eq_zero] at e
  simp only [sgnv_R, cf_be, cf_al]
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 _ _ e
lemma prod_fam {M : Type} [CommMonoid M] (ω : OQ Y N) (f : Y.V → M) : ∏ k : Fin (be ω).1.1, f ((be ω).1.2.1 k) = ∏ i, ∏ k : Fin (al ω i).1.1, f ((al ω i).1.2.1 k) := by
  have := (eq0 ω.1).prod_comp fun k => f (ω.1.2.1 k).1
  rw [Fintype.prod_sigma] at this; exact this.symm
lemma sum_fam (hJ : 0 < J) (hZ : Apt nbr Z) {ω : OQ Y N} (h : ω ∈ GG nbr Z) (F : Y.Λ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < J) : ∑ x, (stt (be ω) t x).elim 0 F = ∑ i, ∑ x, (stt (al ω i) t x).elim 0 F := by
  classical
  have r := (be_mem hJ hZ h).2
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
  simp only [r.st _ t h0 h1]
  by_cases hx : stt (be ω) t x = none
  · rw [hx]; symm; exact Finset.sum_eq_zero fun i _ => by unfold cut; rw [hx, ite_self]; rfl
  · obtain ⟨i, z⟩ := r.ow t h0 h1 x hx
    rw [Finset.sum_eq_single i]
    · unfold cut; rw [if_pos z]
    · intro j _ n; unfold cut; rw [if_neg (hZ.t.dj i j x _ n.symm z)]; rfl
    · intro c; exact absurd (Finset.mem_univ _) c
lemma sg_z (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h1 : (1:ZMod 2) + 1 = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sg, h1]
lemma sg_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, sg_z, ih]
end
open FH.C FH.HI FH.PA FH.PB FHG
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
variable {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)}
/-- **weights**: the weight of the merged configuration is the product of the weights of the components -/
theorem sw_fam (hD : D.Good) (hZ : Apt (nbS d) Z) (y : C.Fld) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z) :
    swF b ε P hor d J y (be ω) = ∏ i, swF b ε P hor d J y (al ω i) := by
  classical
  have hJ : 0 < J := NeZero.pos J
  obtain ⟨bm, r⟩ := be_mem hJ hZ h
  let c : (𝐘).V → ℂ := fun v => (D.τ : ℂ) * Lt.fy y v.1 * sit b (FHG.tor d) (v.1.mat D ε hor) v.2.2 v.2.1
  have hc := prod_fam ω c
  -- exponents
  have ex : ∀ F : b.Λ → ℝ, (∫ t in (0:ℝ)..J, ∑ x, (stt (be ω) t x).elim 0 F) = ∑ i, ∫ t in (0:ℝ)..J, ∑ x, (stt (al ω i) t x).elim 0 F := fun F => by
    rw [← intervalIntegral.integral_finset_sum fun i _ => stt_int b ε hor d (al ω i) F 0 J]
    refine intervalIntegral.integral_congr_ae ?_
    have z : ∀ᵐ t : ℝ, t ≠ J := by rw [ae_iff]; simp
    filter_upwards [z] with t ht hI
    rw [Set.uIoc_of_le (Nat.cast_nonneg J)] at hI
    exact sum_fam hJ hZ h F hI.1.le (lt_of_le_of_ne hI.2 ht)
  have e2 : Complex.exp (-(∫ t in (0:ℝ)..J, ∑ x, (stt (be ω) t x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) + y 2 * qin b ε hor d J (be ω)) =
      ∏ i, Complex.exp (-(∫ t in (0:ℝ)..J, ∑ x, (stt (al ω i) t x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) + y 2 * qin b ε hor d J (al ω i)) := by
    rw [← Complex.exp_sum]; congr 1; unfold qin; rw [ex, ex, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; push_cast; rfl
  have e1 : (∏ k, sg (sgnv (be ω) k) * c ((be ω).1.2.1 k)) = ∏ i, ∏ k, sg (sgnv (al ω i) k) * c ((al ω i).1.2.1 k) := by
    simp only [Finset.prod_mul_distrib]; rw [← hc]
    by_cases nz : ∏ k : Fin (be ω).1.1, c ((be ω).1.2.1 k) = 0
    · rw [nz, mul_zero, mul_zero]
    · congr 1
      rw [← sg_sum, sgn_fam hJ hZ h fun k => ?_, sg_sum]
      · exact Finset.prod_congr rfl fun i _ => sg_sum _ _
      have n := right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 nz k (Finset.mem_univ _))
      have ev := let_even hD b ε hor (ω.1.2.1 k).1.1 _ _ n
      have off := bm.2.1.1.off k
      have : ∀ x, Dl (Y := 𝐘) (ω.1.2.1 k).1 x = (𝐘).par ((ω.1.2.1 k).1.2.2 x) + (𝐘).par ((ω.1.2.1 k).1.2.1 x) := fun x => by
        unfold Dl; split_ifs with hx
        · rfl
        · have o := off x hx
          rw [show (ω.1.2.1 k).1.2.2 x = (𝐘).e from o.2, show (ω.1.2.1 k).1.2.1 x = (𝐘).e from o.1, CharTwo.add_self_eq_zero]
      simp only [this]; rw [Finset.sum_add_distrib]; exact (congrArg (· + _) ev).trans (CharTwo.add_self_eq_zero _)
  unfold swF; exact (congrArg₂ (· * ·) e1 e2).trans Finset.prod_mul_distrib.symm
lemma pite {n : ℕ} (p : Fin n → Prop) [∀ i, Decidable (p i)] [Decidable (∀ i, p i)] : (∏ i, if p i then (1:ℂ) else 0) = if ∀ i, p i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · push_neg at h; obtain ⟨i, hi⟩ := h; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
/-- **(3)**: the path integral of a family is that of the merged configuration -/
theorem W20_fam (hZ : Apt (nbS d) Z) (g : ℝ) (y : C.Fld) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z) :
    W20 b ε P hor d J g y (al ω) = W20 b ε P hor d J g y (fun _ : Fin 1 => be ω) := by
  classical
  have hJ : 0 < J := NeZero.pos J
  obtain ⟨bm, r⟩ := be_mem hJ hZ h
  have mk : (pmB d P hor J).mu g (Finset.univ.biUnion fun i => mkB b ε hor d J (al ω i, false)) = (pmB d P hor J).mu g (Finset.univ.biUnion fun _ : Fin 1 => mkB b ε hor d J (be ω, false)) := by
    refine FH.PC.muB_congr P g fun z hz => ?_
    rw [Finset.mem_biUnion, Finset.mem_biUnion]
    cases z with
    | un x u a a' s =>
      simp only [FH.PD.un_mem, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, k, hk⟩; exact ⟨0, (lq ω.1 i).get k, hk⟩
      · rintro ⟨-, k, hk⟩
        obtain ⟨a, e⟩ := List.mem_iff_get.1 ((lq_mem ω.1 _ k).2 rfl)
        refine ⟨(ω.1.2.1 k).2, a, ?_⟩
        rw [← e] at hk; exact hk
    | _ => exact absurd rfl hz
  unfold W20; rw [mk]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => ?_)
  dsimp only; congr 1
  rw [pite, pite]; refine if_congr ?_ rfl rfl
  have rg : ∀ t : ℝ, 0 < t → t < J → ∀ x, (∀ i, stt (al ω i) t x = none) ↔ stt (be ω) t x = none := fun t t0 tJ x => by
    simp only [r.st _ t t0.le tJ]
    constructor
    · intro H; by_contra c; obtain ⟨i, z⟩ := r.ow t t0.le tJ x c
      have := H i; unfold cut at this; rw [if_pos z] at this; exact c this
    · intro H i; unfold cut; rw [H, ite_self]
  constructor
  · intro H _
    refine ⟨fun i x h1 h2 => ?_, fun x t t0 tJ hx => ?_⟩
    · exact (rg _ (ω₀.2.tm i).1 (ω₀.2.tm i).2 x).1 fun j => (H j).1 i x h1 h2
    · by_contra c
      exact hx ((rg t t0 tJ x).1 fun j => by by_contra q; exact c ((H j).2 x t t0 tJ q))
  · intro H j
    have H := H 0
    refine ⟨fun i x h1 h2 => ?_, fun x t t0 tJ hx => ?_⟩
    · exact (rg _ (ω₀.2.tm i).1 (ω₀.2.tm i).2 x).2 (H.1 i x h1 h2) j
    · exact H.2 x t t0 tJ fun q => hx ((rg t t0 tJ x).2 q j)
end
end FH.PE
#print axioms FH.PE.sgn_fam
#print axioms FH.PE.sw_fam
#print axioms FH.PE.W20_fam
