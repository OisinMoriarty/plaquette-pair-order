/-
V84S_Square. The four partitions of (H22) that do not join the two pairs are
exactly the mean of S*S, one S for both pairs, and S is purely imaginary at
every history. The other partitions are the eleven joining terms `T4`.
CONDITIONAL on `Q84.Need.Request` (only int, meas and Z > 0 are used here)
and on integrability of the single joining terms.
-/
import FH.V84S_Disc

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need FH.V84J
open FH.V84R (nm Sub Slopes Ph esg)

variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {E : Type} [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}

/-- one event in slot 0, one density in slot 1, one time only -/
def p1 {M : ℕ} (f : HI.Site d → ℝ) (i : E) (k : Fin M) : Fin 4 → Coord Unit (Pl d) (Fin M × E) → ℂ :=
  ![fun | .inl _ => 0 | .inr e => if e = (k,i) then 1 else 0, V84Z.row f (), 0, 0]

theorem u1_mem (J m : ℕ) [NeZero J] (s : Bool) (k : ℕ) (r : Unit) :
    0 ≤ (fun _ : Unit => pt J m 1 s k) r ∧ (fun _ : Unit => pt J m 1 s k) r ≤ J := pt_mem (Jpos J) _ _ _ _

variable (b ε P hor c R₀ ρ τ N) in
/-- one pair: R times the current plus the mixed block, for one bin and sign -/
def X4 (f : HI.Site d → ℝ) (o : ℝ) (i : E) (m : ℕ) (s : Bool) (k : Fin (m^2)) (γ : HB d J) : ℂ :=
  let r := Readout.sample (J := J) (fun _ : Unit => pt J m 1 s k) (u1_mem J m s k)
  let Φ := (potN b ε P hor d J c R₀ r (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅
  pairS (p1 f i k 0) (p1 f i k 1) (-(o:ℂ)) (blk (p1 f i k) Φ {0}) (blk (p1 f i k) Φ {1}) (blk (p1 f i k) Φ {0,1})
    (dens d J r γ) (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ)

theorem cut_slopes {T : Type} {r : Readout J T} {z : E → ℂ} (hr : ∀ t f, starRingEnd ℂ (r.read t f) = r.read t f)
    (ho : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e) (hv : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    {M : ℕ} (I : Fin M → Set ℝ) :
    Slopes r (cutO d ρ I) (cutV b ε hor d τ I) (fun e : Fin M × E => z e.2) := by
  refine ⟨hr, fun s x e => ?_, fun s v e => ?_⟩
  · unfold cutO; split
    · exact ho _ _ _
    · simp
  · unfold cutV; split
    · exact hv _ _ _
    · simp

theorem row_real {T F : Type} [Fintype T] (f : HI.Site d → ℝ) (t : T) (q : Coord T (Pl d) F) :
    starRingEnd ℂ (V84Z.row f t q) = V84Z.row f t q := by
  rcases q with ⟨t',y⟩ | e
  · simp only [V84Z.row]; split_ifs
    · exact Complex.conj_ofReal _
    · exact map_zero _
  · exact map_zero _

/-- **S has no real part.** -/
theorem X4_im (hD : D.Good) {z : E → ℂ} (ho : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hv : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e) (f : HI.Site d → ℝ) (o : ℝ) {i : E} (hi : z i = -1)
    (m : ℕ) (s : Bool) (k : Fin (m^2)) (γ : HB d J) : (X4 b ε P hor c R₀ ρ τ N f o i m s k γ).re = 0 := by
  have hs := cut_slopes (d := d) (b := b) (ε := ε) (hor := hor) (r := Readout.sample (J := J)
    (fun _ : Unit => pt J m 1 s k) (u1_mem J m s k)) (V84R.sample_real (u1_mem J m s k)) ho hv (bin J (m^2))
  have hc : V84R.Cur (p1 (d := d) f i k) (fun e : Fin (m^2) × E => z e.2) := by
    refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
    · intro j q
      fin_cases j
      · rcases q with q | q
        · exact map_zero _
        · change starRingEnd ℂ (if _ then _ else _) = if _ then _ else _
          split_ifs <;> simp
      · rcases q with q | q
        · exact row_real (F := Fin (m^2) × E) f () (.inl q)
        · exact map_zero _
      · exact map_zero _
      · exact map_zero _
    · intro e
      by_cases he : e = (k,i)
      · right; rw [he]; exact hi
      · left; exact ⟨if_neg he, rfl⟩
  have h := (hc.pair (ι := Fin γ.1.1.1) ((V84R.ph_pot (P := P) (c := c) (R₀ := R₀) hD hs N).on Finset.univ γ ∅)
    (f := dens d J (Readout.sample (J := J) (fun _ : Unit => pt J m 1 s k) (u1_mem J m s k)) γ)
    (g := V84Z.slope d J (cutO d ρ (bin J (m^2))) γ) (fun t x => hs.read _ _) (fun j e => by
      unfold V84Z.slope
      generalize γ.1.1.2.2 j = q
      cases q with
      | inl a => exact hs.ord _ _ _
      | inr _ => simp) (-o) 0).1
  rw [Complex.ofReal_neg] at h
  exact h

/-- the pair factors of the four slot family are readings of `X4` -/
theorem pair_read (f g : HI.Site d → ℝ) (o o' : ℝ) (i j : E) (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (γ : HB d J) :
    let r := Readout.sample (J := J) (u4 J m s s' k l) (u4_mem J m s s' k l)
    let Φ := (potN b ε P hor d J c R₀ r (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅
    let p := p4 (d := d) f g i j k l
    pairS (p 0) (p 1) (-(o:ℂ)) (blk p Φ {0}) (blk p Φ {1}) (blk p Φ {0,1}) (dens d J r γ)
        (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ) = X4 b ε P hor c R₀ ρ τ N f o i m s k γ ∧
      pairS (p 2) (p 3) (-(o':ℂ)) (blk p Φ {2}) (blk p Φ {3}) (blk p Φ {2,3}) (dens d J r γ)
        (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ) = X4 b ε P hor c R₀ ρ τ N g o' j m s' l γ := by
  intro r Φ p
  have inj (t : Bool) : Function.Injective (nm (X := Pl d) (fun _ : Unit => t) (id : Fin (m^2) × E → _)) := by
    rintro (⟨⟨⟩,x⟩ | e) (⟨⟨⟩,y⟩ | e') h
    · have : x = y := by simpa [nm] using h
      rw [this]
    · simp [nm] at h
    · simp [nm] at h
    · have : e = e' := by simpa [nm] using h
      rw [this]
  -- event slot
  have ev (t : Bool) (k : Fin (m^2)) (i : E) (f : HI.Site d → ℝ) :
      (∀ q, ptest (d := d) k i (nm (fun _ : Unit => t) id q) = p1 f i k 0 q) ∧
      ∀ q, q ∉ Set.range (nm (X := Pl d) (fun _ : Unit => t) (id : Fin (m^2) × E → _)) → ptest (d := d) k i q = 0 := by
    constructor
    · rintro (⟨⟨⟩,x⟩ | e)
      · rfl
      · by_cases he : e = (k,i)
        · exact (if_pos he).trans (if_pos he).symm
        · exact (if_neg he).trans (if_neg he).symm
    · rintro (⟨t',x⟩ | e) h
      · rfl
      · exact (h ⟨.inr e, rfl⟩).elim
  have de (t : Bool) (k : Fin (m^2)) (i : E) (f : HI.Site d → ℝ) :
      (∀ q, V84Z.row f t (nm (fun _ : Unit => t) id q) = p1 (d := d) f i k 1 q) ∧
      ∀ q, q ∉ Set.range (nm (X := Pl d) (fun _ : Unit => t) (id : Fin (m^2) × E → _)) →
        V84Z.row (E := Fin (m^2) × E) f t q = 0 := by
    constructor
    · rintro (⟨⟨⟩,x⟩ | e)
      · change V84Z.row (E := Fin (m^2) × E) f t (.inl (t,x)) = V84Z.row (E := Fin (m^2) × E) f () (.inl ((),x))
        simp [V84Z.row]
      · rfl
    · rintro (⟨t',x⟩ | e) h
      · have : t' ≠ t := fun e => h ⟨.inl ((),x), by simp [nm, e]⟩
        simp [V84Z.row, this]
      · rfl
  have gen (t : Bool) (s₀ : Bool) (k₀ : Fin (m^2)) (i₀ : E) (f₀ : HI.Site d → ℝ) (o₀ : ℝ)
      (hu : u4 J m s s' k l t = pt J m 1 s₀ k₀) (π : Equiv.Perm (Fin 4)) (i1 i2 : Fin 4) (h12 : i1 < i2)
      (π1 : π i1 = 0) (π2 : π i2 = 1) (q1 : p i1 = ptest k₀ i₀) (q2 : p i2 = V84Z.row f₀ t) :
      pairS (p i1) (p i2) (-(o₀:ℂ)) (blk p Φ {i1}) (blk p Φ {i2}) (blk p Φ {i1,i2}) (dens d J r γ)
        (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ) = X4 b ε P hor c R₀ ρ τ N f₀ o₀ i₀ m s₀ k₀ γ := by
    have hsub : Sub (Readout.sample (J := J) (fun _ : Unit => pt J m 1 s₀ k₀) (u1_mem J m s₀ k₀))
        (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) r (cutO d ρ (bin J (m^2)))
        (cutV b ε hor d τ (bin J (m^2))) (fun _ => t) id :=
      ⟨fun _ F => by
        change ((F (u4 J m s s' k l t) : ℝ) : ℂ) = ((F (pt J m 1 s₀ k₀) : ℝ) : ℂ)
        rw [hu], fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have hR := (Sw.re_pot (π := π) (P := P) (c := c) (R₀ := R₀) hsub N).on Finset.univ γ ∅
    have a1 : ∀ q, p i1 (nm (fun _ : Unit => t) id q) = p1 f₀ i₀ k₀ 0 q := by rw [q1]; exact (ev t k₀ i₀ f₀).1
    have a0 := (ev t k₀ i₀ f₀).2
    rw [← q1] at a0
    have b1 : ∀ q, p i2 (nm (fun _ : Unit => t) id q) = p1 f₀ i₀ k₀ 1 q := by rw [q2]; exact (de t k₀ i₀ f₀).1
    have b0 := (de t k₀ i₀ f₀).2
    rw [← q2] at b0
    unfold X4 pairS
    beta_reduce
    rw [hR.blk1 (inj t) π1 a1 a0, hR.blk1 (inj t) π2 b1 b0, hR.blk2 (inj t) h12 (by decide) π1 π2 a1 a0 b1 b0]
    congr 2
    · congr 2
      rw [← one_exposure, ← one_exposure]
      unfold V84Z.one
      refine Sw.pull (inj t) b1 b0 ?_
      rintro (⟨⟨⟩,x⟩ | e)
      · exact hsub.read () _
      · rfl
    · congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← one_event (T := Bool) (X := Pl d), ← one_event (T := Unit) (X := Pl d)]
      unfold V84Z.one
      refine Sw.pull (inj t) a1 a0 ?_
      rintro (⟨⟨⟩,x⟩ | e) <;> rfl
  exact ⟨gen false s k i f o rfl 1 0 1 (by decide) rfl rfl rfl rfl,
    gen true s' l j g o' rfl ⟨![2,3,0,1], ![2,3,0,1], by decide, by decide⟩ 2 3 (by decide) rfl rfl rfl rfl⟩

variable (b ε P hor c R₀ ρ τ N) in
/-- one joining term, per bonds, bins and signs -/
def I4 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (s s' : Bool) (e e' : Link d)
    (k l : Fin (m^2)) (n : Fin 11) (γ : HB d J) : ℂ :=
  let r := Readout.sample (J := J) (u4 J m s s' k l) (u4_mem J m s s' k l)
  item (p4 (d := d) (f e) (f e') (a e) (a e') k l) (-(o e:ℂ)) (-(o e':ℂ)) (dens d J r γ)
    (V84Z.slope d J (cutO d ρ (bin J (m^2))) γ)
    ((potN b ε P hor d J c R₀ r (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅) n

variable (b ε P hor c R₀ ρ τ N) in
/-- the n-th of the eleven terms, all bonds, bins and signs -/
def T4 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (n : Fin 11) : ℝ :=
  (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2),
    ∫ γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ ∂law b ε P hor d J c R₀ N).re

variable (b ε P hor c R₀ ρ τ N) in
def S4 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (γ : HB d J) : ℂ :=
  (∑ s : Bool, ∑ e, ∑ k : Fin (m^2), X4 b ε P hor c R₀ ρ τ N (f e) (o e) (a e) m s k γ) / 2

theorem reCLM_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {F : Ω → ℂ} (h : Integrable F ν) :
    ∫ ω, (F ω).re ∂ν = (∫ ω, F ω ∂ν).re := by
  simpa using Complex.reCLM.integral_comp_comm h

theorem split4 (hD : D.Good) (h₂ : 2 ≤ d) (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {z : E → ℂ} (ho : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hv : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {a : Link d → E} (ha : ∀ e, z (a e) = -1) (m : ℕ)
    (hI : ∀ s s' e e' k l n, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n) (law b ε P hor d J c R₀ N)) :
    (∀ γ : HB d J, (S4 b ε P hor c R₀ ρ τ N f o a m γ).re = 0) ∧
    (disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m).re =
      (∫ γ, (S4 b ε P hor (J := J) c R₀ ρ τ N f o a m γ * S4 b ε P hor c R₀ ρ τ N f o a m γ).re ∂law b ε P hor d J c R₀ N) +
        ∑ n, T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n := by
  have hZ := Request.Zpos h
  let X (s : Bool) (e : Link d) (k : Fin (m^2)) (γ : HB d J) := X4 b ε P hor c R₀ ρ τ N (f e) (o e) (a e) m s k γ
  constructor
  · intro γ
    unfold S4
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re, Complex.re_sum,
      Finset.sum_eq_zero fun s _ => ?_, zero_div]
    rw [Complex.re_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_eq_zero fun k _ => X4_im hD ho hv (f e) (o e) (ha e) m s k γ
  have one (s s' e e' k l) : Integrable (fun γ => X s e k γ * X s' e' l γ) (law b ε P hor d J c R₀ N) ∧
      con (p4 (f e) (f e') (a e) (a e') k l) ![0,-(o e:ℂ),0,-(o e':ℂ)]
        (eb b ε P hor d J c R₀ ρ τ N m (u4 J m s s' k l) (u4_mem J m s s' k l)) / (Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, X s e k γ * X s' e' l γ ∂law b ε P hor d J c R₀ N +
        ∑ n, ∫ γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ ∂law b ε P hor d J c R₀ N := by
    have hp : Shape (p4 (d := d) (f e) (f e') (a e) (a e') k l) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hi := h.int (m^2) _ (bins (J := J) (m^2)) _ (u4_mem J m s s' k l)
    obtain ⟨h1, h2⟩ := con_law b ε P hor d J c R₀ _ _ _ hD h₂ N hi hZ h.meas (p4 (d := d) (f e) (f e') (a e) (a e') k l)
      ![0,-(o e:ℂ),0,-(o e':ℂ)]
    have q (γ : HB d J) : HY.p15 (off ![0,-(o e:ℂ),0,-(o e':ℂ)] (blk (p4 (d := d) (f e) (f e') (a e) (a e') k l)
        (WJ b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
          (cutV b ε hor d τ (bin J (m^2))) N γ))) =
        X s e k γ * X s' e' l γ + ∑ n, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ := by
      refine (fourth_terms hp _ _ _ _ _).trans ?_
      have := pair_read (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (ρ := ρ) (τ := τ) (N := N)
        (f e) (f e') (o e) (o e') (a e) (a e') m s s' k l γ
      exact congrArg₂ (· + ·) (congrArg₂ (· * ·) this.1 this.2) rfl
    simp only [q] at h1 h2
    have hs : Integrable (fun γ => ∑ n, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ) (law b ε P hor d J c R₀ N) :=
      integrable_finset_sum _ fun n _ => hI s s' e e' k l n
    have hq : Integrable (fun γ => X s e k γ * X s' e' l γ) (law b ε P hor d J c R₀ N) :=
      (h2.sub hs).congr (ae_of_all _ fun γ => add_sub_cancel_right _ _)
    refine ⟨hq, ?_⟩
    rw [integral_add hq hs, integral_finset_sum _ fun n _ => hI s s' e e' k l n] at h1
    exact h1
  have sq (γ : HB d J) : S4 b ε P hor c R₀ ρ τ N f o a m γ * S4 b ε P hor c R₀ ρ τ N f o a m γ =
      avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, X s e k γ * X s' e' l γ := by
    have hh (s s') : ∑ e, ∑ e', ∑ k, ∑ l, X s e k γ * X s' e' l γ = (∑ e, ∑ k, X s e k γ) * ∑ e, ∑ k, X s' e k γ := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_mul_sum]
    unfold avB S4
    simp only [hh, Fintype.sum_bool]
    ring
  have iA (s s') : Integrable (fun γ => ∑ e, ∑ e', ∑ k, ∑ l, X s e k γ * X s' e' l γ) (law b ε P hor d J c R₀ N) :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => (one s s' e e' k l).1
  have iS : Integrable (fun γ => S4 b ε P hor (J := J) c R₀ ρ τ N f o a m γ * S4 b ε P hor c R₀ ρ τ N f o a m γ) (law b ε P hor d J c R₀ N) := by
    simp only [sq]
    exact (integrable_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => iA s s').div_const 4
  have eS : ∫ γ, S4 b ε P hor (J := J) c R₀ ρ τ N f o a m γ * S4 b ε P hor c R₀ ρ τ N f o a m γ ∂law b ε P hor d J c R₀ N =
      avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, ∫ γ, X s e k γ * X s' e' l γ ∂law b ε P hor d J c R₀ N := by
    simp only [sq]
    unfold avB
    rw [integral_div, integral_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => iA s s']
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finset_sum _ fun s' _ => iA s s']
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => (one s s' e e' k l).1]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => (one s s' e e' k l).1]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => (one s s' e e' k l).1]
    exact Finset.sum_congr rfl fun k _ => integral_finset_sum _ fun l _ => (one s s' e e' k l).1
  have re1 := reCLM_int iS
  rw [re1, eS]
  unfold T4 disc4
  rw [← Complex.re_sum, ← avB_sum, ← Complex.add_re]
  congr 1
  unfold avB
  rw [← add_div]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => (one s s' e e' k l).2
end FH.V84S
#print axioms FH.V84S.X4_im
#print axioms FH.V84S.pair_read
#print axioms FH.V84S.split4
