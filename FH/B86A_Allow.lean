/-
FH.B86A_Allow. A second allowance for the labels of a stage. `re F B` has the labels of F with the size B a in place of
A. The five families of C.5 built from re F B have the same supports, masses and flags as those built from F; `next`
is the size which the second allowance gets. So the book of C.7 (C_10, `new_B`) runs for the second allowance.
-/
import FH.CN_C10
import FH.B86S_Input
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86A
open Classical FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B

variable {M : PM} {g : ℝ} {F : Fam M g}

/-- the same labels with the sizes B -/
def re (F : Fam M g) (B : F.ι → ℝ) : Fam M g := ⟨F.ι, fun a => {F.lab a with A := B a}⟩

/-- the scalar data of the footprint -/
structure Alike (L L' : Label M g) : Prop where
  S : L.S = L'.S
  m : L.m = L'.m
  fsum : L.fsum = L'.fsum

section conv
variable (U : Pot M) (F) (B : F.ι → ℝ) (r : ℝ) (b j : ℕ) (c₀ e : ℝ)

def pconv : Particle F b → Particle (re F B) b
  | .inl a => .inl a
  | .inr a => .inr ⟨a.1,a.2⟩

theorem pconv_inj : Function.Injective (pconv F B b) := by
  rintro (a|a) (a'|a') h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have h1 : a.1 = a'.1 := congrArg Subtype.val (Sum.inr.inj h)
    exact congrArg Sum.inr (Subtype.ext h1)

theorem pconv_tS (p : Particle F b) : tS r b (pconv F B b p).lab = tS r b p.lab := by cases p <;> rfl
theorem pconv_S (p : Particle F b) : (pconv F B b p).lab.S = p.lab.S := by cases p <;> rfl
theorem pconv_tru (p : Particle F b) : (pconv F B b p).tru = p.tru := by cases p <;> rfl
theorem pconv_m (p : Particle F b) : ((pconv F B b p).asLabel U (re F B) r b c₀).m = (p.asLabel U F r b c₀).m := by cases p <;> rfl
theorem pconv_fsum (p : Particle F b) : ((pconv F B b p).asLabel U (re F B) r b c₀).fsum = (p.asLabel U F r b c₀).fsum := by cases p <;> rfl

def cconv (c : CIx F r b) : CIx (re F B) r b := ⟨⟨c.1.1,fun i => pconv F B b (c.1.2 i)⟩, c.2.1,
  by
    simp only [pconv_tS]
    exact c.2.2.1,
  by
    simp only [pconv_tru, pconv_S]
    exact c.2.2.2⟩

theorem cconv_inj : Function.Injective (cconv F B r b) := by
  rintro ⟨⟨n,p⟩,h⟩ ⟨⟨n',p'⟩,h'⟩ e
  have e1 := congrArg Subtype.val e
  have e2 : n = n' := congrArg Sigma.fst e1
  subst e2
  have e3 : (fun i => pconv F B b (p i)) = fun i => pconv F B b (p' i) := eq_of_heq (Sigma.mk.inj e1).2
  have : p = p' := funext fun i => pconv_inj F B b (congrFun e3 i)
  subst this; rfl

def conv : (newFam U F r b j c₀ e).ι → (newFam U (re F B) r b j c₀ e).ι
  | .inl c => .inl (cconv F B r b c)
  | .inr (.inl a) => .inr (.inl ⟨a.1,a.2⟩)
  | .inr (.inr (k,a)) => .inr (.inr (k,⟨a.1,a.2⟩))

theorem conv_inj : Function.Injective (conv F U B r b j c₀ e) := by
  rintro (a|a|⟨k,a⟩) (a'|a'|⟨k',a'⟩) h
  · exact congrArg Sum.inl (cconv_inj F B r b (Sum.inl.inj h))
  · cases h
  · cases h
  · cases h
  · have h1 : a.1 = a'.1 := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
    exact congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext h1)
  · cases h
  · cases h
  · cases h
  · have h0 := Sum.inr.inj (Sum.inr.inj h)
    have h1 : k = k' := congrArg Prod.fst h0
    have h2 : a.1 = a'.1 := congrArg (fun x => x.2.1) h0
    have h3 : a = a' := Subtype.ext h2
    rw [h1,h3]

set_option maxHeartbeats 1000000 in
theorem conv_alike (a : (newFam U F r b j c₀ e).ι) :
    Alike ((newFam U F r b j c₀ e).lab a) ((newFam U (re F B) r b j c₀ e).lab (conv F U B r b j c₀ e a)) := by
  rcases a with c | a | ⟨k,a⟩
  · refine ⟨?_,?_,?_⟩
    · change Finset.univ.biUnion (fun i => tS r b (c.1.2 i).lab) = Finset.univ.biUnion fun i => tS r b (pconv F B b (c.1.2 i)).lab
      simp only [pconv_tS]
    · change ∑ i, ((c.1.2 i).asLabel U F r b c₀).m = ∑ i, ((pconv F B b (c.1.2 i)).asLabel U (re F B) r b c₀).m
      simp only [pconv_m]
    · change ∑ a : (Σ i, ((c.1.2 i).asLabel U F r b c₀).nF), ((c.1.2 a.1).asLabel U F r b c₀).r a.2 ^ (3/2:ℝ) =
        ∑ a : (Σ i, ((pconv F B b (c.1.2 i)).asLabel U (re F B) r b c₀).nF), ((pconv F B b (c.1.2 a.1)).asLabel U (re F B) r b c₀).r a.2 ^ (3/2:ℝ)
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (pconv_fsum F U B r b c₀ (c.1.2 i)).symm
  · exact ⟨rfl,rfl,rfl⟩
  · match k with
    | 0 => exact ⟨rfl,rfl,rfl⟩
    | 1 => exact ⟨rfl,rfl,rfl⟩
    | 2 => exact ⟨rfl,rfl,rfl⟩

/-- **the size which the second allowance gets** -/
def next (a : (newFam U F r b j c₀ e).ι) : ℝ := ((newFam U (re F B) r b j c₀ e).lab (conv F U B r b j c₀ e a)).A

/-- the size of a particle -/
def psize (p : Particle F b) : ℝ := ((pconv F B b p).asLabel U (re F B) r b c₀).A
end conv

variable {U : Pot M} {B : F.ι → ℝ} {r : ℝ} {b j : ℕ} {c₀ e : ℝ}

theorem psize_le (h0 : ∀ a, 0 ≤ (F.lab a).A) (h : ∀ a, (F.lab a).A ≤ B a) (hr : 0 ≤ r) (p : Particle F b) :
    0 ≤ (p.asLabel U F r b c₀).A ∧ (p.asLabel U F r b c₀).A ≤ psize F U B r b c₀ p := by
  cases p with
  | inl a => exact ⟨h0 a,h a⟩
  | inr a =>
    change 0 ≤ 6*r^6*((F.lab a.1).A * _) ∧ 6*r^6*((F.lab a.1).A * _) ≤ 6*r^6*(B a.1 * _)
    have := h0 a.1
    exact ⟨by positivity,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h a.1) (Real.exp_pos _).le) (by positivity)⟩

theorem next_ge (h0 : ∀ a, 0 ≤ (F.lab a).A) (h : ∀ a, (F.lab a).A ≤ B a) (hr : 0 ≤ r) (he : 0 ≤ e) (a) :
    ((newFam U F r b j c₀ e).lab a).A ≤ next F U B r b j c₀ e a := by
  rcases a with c | a | ⟨k,a⟩
  · change (c.1.1.factorial:ℝ)⁻¹ * ∏ i, _ ≤ (c.1.1.factorial:ℝ)⁻¹ * ∏ i, _
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_) (by positivity)
    · exact (psize_le h0 h hr _).1
    · exact (psize_le h0 h hr _).2
  · exact h a.1
  · have h1 := h0 a.1
    have h2 := h a.1
    fin_cases k
    · exact h2
    · exact mul_le_mul_of_nonneg_right h2 he
    · exact mul_le_mul_of_nonneg_right (psize_le (U := U) (c₀ := c₀) h0 h hr (.inr a : Particle F b)).2 he

/-- the book of the second allowance -/
theorem next_book {c : Cst} {l x : ℝ} (h : BLe c (newFam U (re F B) r b j c₀ e) l x) :
    BLe c (re (newFam U F r b j c₀ e) (next F U B r b j c₀ e)) l x := by
  intro z T hT
  have H := h z (T.map ⟨conv F U B r b j c₀ e,conv_inj F U B r b j c₀ e⟩) (by
    intro a ha
    obtain ⟨a',h1,rfl⟩ := Finset.mem_map.1 ha
    have := hT a' h1
    exact (conv_alike F U B r b j c₀ e a').S ▸ this)
  rw [Finset.sum_map] at H
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) H
  have k := conv_alike F U B r b j c₀ e a
  have e1 : ((re (newFam U F r b j c₀ e) (next F U B r b j c₀ e)).lab a).m = _ := k.m
  have e2 : ((re (newFam U F r b j c₀ e) (next F U B r b j c₀ e)).lab a).fsum = _ := k.fsum
  unfold Label.book
  rw [e1,e2]; rfl

section start
variable {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

/-- the state of a stage with the second allowance -/
theorem re_start (st : StartS mG ok agree c R₀ j U F) (h : ∀ a, (F.lab a).A ≤ B a) (hB : BLe c (re F B) (c.lam R₀ j) 1) :
    StartS mG ok agree c R₀ j U (re F B) :=
  ⟨st.per,st.lc,fun a => ⟨FH.B86S.raise_ok (st.lab a).1 (h a),(st.lab a).2⟩,st.okm,st.pot,st.c17,hB⟩

/-- **one stage of the second book** -/
theorem next_ble (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok)
    (st : StartS mG ok agree c R₀ j U F) (h : ∀ a, (F.lab a).A ≤ B a) (hB : BLe c (re F B) (c.lam R₀ j) 1)
    (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) (h6 : 5 ≤ R₀) :
    BLe c (re (newFam U F (c.Rj R₀ j) (2^j) j c.c₀ (c.eps R₀ j)) (next F U B (c.Rj R₀ j) (2^j) j c.c₀ (c.eps R₀ j)))
      (c.lam R₀ (j+1)) 1 := by
  have H := next_book (FH.R6.CN.new_B hM hc th hk (re_start st h hB) h5)
  have hR := FH.R6.Rj_ge0 hc th.h1 j
  have r1 := FH.R6.Rj1 hc th.h1 j
  intro z T hT
  refine (H z T hT).trans ?_
  rw [div_le_one (by positivity)]
  exact (h6.trans hR).trans (le_self_pow₀ r1 (by norm_num))
end start

#print axioms conv_alike
#print axioms next_ge
#print axioms next_ble
end FH.B86A
