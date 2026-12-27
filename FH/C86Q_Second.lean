/-
C86Q_Second. First and second mixed derivatives of `(product of events) * e^V`
in slots 0 and 1, for the families without readout. The events are linear in
the probes, so an event contributes nothing to its own second derivative:
this is the same-event subtraction of (H16).
-/
import FH.C86Q_Path
import FH.C86Z_Inv

open MeasureTheory Filter FH.C Function
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.W13.Slot (vacant)

section algebra
variable {α : Type} [Fintype α]

/-- mixed second derivative, a in slot 0 and b in slot 1 -/
def pairCF (a b : α) (X : Jet α) : ℂ := X (update (update vacant 0 (some a)) 1 (some b))

theorem s1_blank (b : α) (X : Jet α) : singletonCF 1 b (blank 0 X) = singletonCF 1 b X := by
  unfold singletonCF
  rw [blank_apply, if_pos]
  simp [vacant]

theorem s1_hit (a b : α) (X : Jet α) : singletonCF 1 b (hit (fun _ : Unit => a) 0 X) = pairCF a b X := by
  unfold singletonCF pairCF
  rw [hit_apply, if_pos (by simp [vacant])]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [update_comm (by decide)]

theorem pair_mul (a b : α) (X Y : Jet α) : pairCF a b (X * Y) =
    Jet.zeroProbe X * pairCF a b Y + singletonCF 1 b X * singletonCF 0 a Y +
      (singletonCF 0 a X * singletonCF 1 b Y + pairCF a b X * Jet.zeroProbe Y) := by
  rw [← s1_hit, hit_mul]
  have add (U V : Jet α) : singletonCF 1 b (U + V) = singletonCF 1 b U + singletonCF 1 b V := rfl
  rw [add, singletonCF_mul, singletonCF_mul, zero_blank, zero_blank, s1_blank, s1_blank, s1_hit, s1_hit,
    singletonCF_hit, singletonCF_hit]

theorem pair_exp (a b : α) (V : Jet α) : pairCF a b (expJ V) =
    Complex.exp (Jet.zeroProbe V) * (pairCF a b V + singletonCF 0 a V * singletonCF 1 b V) := by
  rw [← s1_hit, hit_expJ, singletonCF_mul, zero_blank, zero_expJ, s1_blank, s1_hit, singletonCF_hit, singletonCF_exp]
  ring

/-- events with factor one at zero probe -/
theorem prod_legs {ι : Type*} (s : Finset ι) (X : ι → Jet α) (h0 : ∀ i, Jet.zeroProbe (X i) = 1) (a b : α)
    (h2 : ∀ i, pairCF a b (X i) = 0) :
    Jet.zeroProbe (∏ i ∈ s, X i) = 1 ∧ (∀ (j : Fin 4) e, singletonCF j e (∏ i ∈ s, X i) = ∑ i ∈ s, singletonCF j e (X i)) ∧
      pairCF a b (∏ i ∈ s, X i) = (∑ i ∈ s, singletonCF 0 a (X i)) * (∑ i ∈ s, singletonCF 1 b (X i)) -
        ∑ i ∈ s, singletonCF 0 a (X i) * singletonCF 1 b (X i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun j e => by simp [singletonCF_one], ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, sub_zero]
    rw [← s1_hit, hit_one]; rfl
  | insert i s hi ih =>
    obtain ⟨i0,i1,i2⟩ := ih
    refine ⟨by rw [Finset.prod_insert hi, map_mul, h0, i0, one_mul], fun j e => ?_, ?_⟩
    · rw [Finset.prod_insert hi, singletonCF_mul, h0, i0, i1, Finset.sum_insert hi]; ring
    · rw [Finset.prod_insert hi, pair_mul, h0, h2, i0, i1, i1, i2, Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]; ring

theorem linear_legs (f : α → ℂ) (a b : α) : (∀ (j : Fin 4) e, singletonCF j e (linear f) = f e) ∧ pairCF a b (linear f) = 0 := by
  refine ⟨fun j e => ?_, ?_⟩
  · unfold singletonCF
    rw [linear_leg f vacant j rfl e, if_pos rfl]
  · unfold pairCF
    rw [linear_leg f _ 1 (by simp [vacant]) b, if_neg]
    intro h
    have := congrFun h 0
    simp [vacant] at this
end algebra

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

/-- the slope of an ordinary event, 0 at a mark -/
def evf {E : Type} (ρ : ℝ → Ac d → E → ℂ) (t : ℝ) (a : Ac d) : E → ℂ := match a with
  | .inl a => ρ t (.inl a)
  | .inr _ => 0

/-- the event factors without readout -/
theorem whole_legs {E : Type} [Fintype E] (ρ : ℝ → Ac d → E → ℂ) (γ : HB d J) (e e' : E) :
    let g : Fin γ.1.1.1 → E → ℂ := fun i => evf ρ (γ.1.2 i) (γ.1.1.2.2 i)
    let W := Interface.wholeJ d J (noRead J) ρ γ
    Jet.zeroProbe W = 1 ∧ (∀ (j : Fin 4) (x : E), singletonCF j (.inr x) W = ∑ i, g i x) ∧
      pairCF (.inr e) (.inr e') W = (∑ i, g i e) * (∑ i, g i e') - ∑ i, g i e * g i e' := by
  intro g W
  have hW : W = ∏ i, eventJ 1 (g i) (0 : C86Z.Coord Empty (Pl d) E → ℂ) := by
    have h1 : C86Z.weight (exposure (T := Empty) (X := Pl d) (E := E) fun t x => (noRead J).read t fun u => ((vl γ.1 x u).n : ℝ)) 0 = 1 := by
      have : (exposure (T := Empty) (X := Pl d) (E := E) fun t x => (noRead J).read t fun u => ((vl γ.1 x u).n : ℝ)) = 0 := by
        funext x; rcases x with ⟨t,_⟩ | e
        · exact t.elim
        · rfl
      rw [this]
      have l0 : linear (0 : C86Z.Coord Empty (Pl d) E → ℂ) = 0 := by
        have := linear_add (0 : C86Z.Coord Empty (Pl d) E → ℂ) 0
        simpa using this
      have e0 : expJ (0 : Jet (C86Z.Coord Empty (Pl d) E)) = 1 := by
        have z : tailJ (0 : Jet (C86Z.Coord Empty (Pl d) E)) = 0 := by
          have hb : (Jet.base 0 : Jet (C86Z.Coord Empty (Pl d) E)) = 0 := map_zero Jet.scalar
          unfold tailJ; rw [map_zero, hb, sub_zero]
        unfold expJ e4
        rw [z, map_zero, Complex.exp_zero, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => by rw [pow_succ, mul_zero, mul_zero])]
        simp
        exact one_mul (1 : Jet (C86Z.Coord Empty (Pl d) E))
      unfold C86Z.weight
      rw [l0, e0]
      simp
      rfl
    change pathJ _ _ _ _ _ = _
    unfold pathJ
    rw [h1, one_mul, show (Jet.base 1 : Jet (C86Z.Coord Empty (Pl d) E)) = 1 from rfl, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rfl
  have ev (i) : eventJ 1 (g i) (0 : C86Z.Coord Empty (Pl d) E → ℂ) = Jet.base 1 + linear (eventOnly (g i)) := by
    unfold eventJ; simp
  have L (i) := linear_legs (eventOnly (T := Empty) (X := Pl d) (g i)) (.inr e) (.inr e')
  have s0 (i) (j : Fin 4) (x : E) : singletonCF j (.inr x) (eventJ 1 (g i) (0 : C86Z.Coord Empty (Pl d) E → ℂ)) = g i x := by
    rw [ev]
    change singletonCF j _ (Jet.base 1) + singletonCF j _ (linear _) = _
    rw [singletonCF_base, (L i).1, zero_add]; rfl
  have p0 (i) : pairCF (.inr e) (.inr e') (eventJ 1 (g i) (0 : C86Z.Coord Empty (Pl d) E → ℂ)) = 0 := by
    rw [ev]
    change pairCF (.inr e) (.inr e') (1 : Jet (C86Z.Coord Empty (Pl d) E)) + pairCF (α := C86Z.Coord Empty (Pl d) E) (.inr e) (.inr e') (linear _) = _
    rw [(L i).2, add_zero, ← s1_hit, hit_one]; rfl
  have := prod_legs Finset.univ (fun i => eventJ 1 (g i) (0 : C86Z.Coord Empty (Pl d) E → ℂ)) (fun i => zero_event _ _) (.inr e) (.inr e') p0
  rw [hW]
  refine ⟨this.1, fun j x => ?_, ?_⟩
  · rw [this.2.1]; exact Finset.sum_congr rfl fun i _ => s0 i j x
  · rw [this.2.2]; simp only [s0]

/-- the whole integrand: W_e = a_e + V_e, and the two extra second-order terms -/
theorem both_legs {E : Type} [Fintype E] (ρ : ℝ → Ac d → E → ℂ) (γ : HB d J) (V : Jet (C86Z.Coord Empty (Pl d) E)) (e e' : E) :
    let g : Fin γ.1.1.1 → E → ℂ := fun i => evf ρ (γ.1.2 i) (γ.1.1.2.2 i)
    let W := Interface.wholeJ d J (noRead J) ρ γ * expJ V
    singletonCF 0 (.inr e) W = Complex.exp (Jet.zeroProbe V) * (∑ i, g i e + singletonCF 0 (.inr e) V) ∧
    pairCF (.inr e) (.inr e') W = Complex.exp (Jet.zeroProbe V) *
      ((∑ i, g i e + singletonCF 0 (.inr e) V) * (∑ i, g i e' + singletonCF 1 (.inr e') V) - ∑ i, g i e * g i e' +
        pairCF (.inr e) (.inr e') V) := by
  intro g W
  obtain ⟨h0,h1,h2⟩ := whole_legs ρ γ e e'
  refine ⟨?_, ?_⟩
  · rw [singletonCF_mul, h0, h1, zero_expJ, singletonCF_exp]; ring
  · rw [pair_mul, h0, h1, h1, h2, zero_expJ, singletonCF_exp, singletonCF_exp, pair_exp]; ring

/-- at zero probe the potential is the scalar one, and real -/
theorem leg_base {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (hD : D.Good) {ρ : ℝ → Ac d → E → ℂ}
    {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {e' : E} {s : Slope b ε hor d} (hs : Carries ρ τ e' Complex.I s) (γ : HB d J) (G) :
    Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G) =
      ((((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ G).re : ℝ) : ℂ) := by
  have h1 := (C86Z.Physical.torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1.on Finset.univ γ G
  have h2 := ((stage_fits (k := ⟨0,.inr e',.inr (),0⟩)
    (carries_in (r := r) (P := P) rfl hs (law P J (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
      (fun _ _ _ _ => by simp [Pick.value, law]))
    (carries_out (r := r) (P := P) (J := J) (c := c) hD rfl hs (marks (P := P) (J := J) (c := c) (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
      (fun _ _ _ _ _ => by simp [Pick.value, marks])) c R₀ N).1.fibre (meets b ε P hor d J c R₀ N Finset.univ) γ G).base
  have h4 := on_fibre (N := N) (c := c) (R₀ := R₀) (P := P) r ρ τ Finset.univ γ G
  have h3 := h1.symm.trans ((congrArg Jet.zeroProbe h4).trans h2)
  rw [h1]
  change (Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ G = _ at h3
  change (Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ G = _
  rw [h3, Complex.ofReal_re]

#print axioms both_legs
#print axioms leg_base
end FH.C86Q
