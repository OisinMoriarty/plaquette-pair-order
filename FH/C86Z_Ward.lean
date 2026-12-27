/-
H.8(a). Propagate the finite, time-dependent shift together with all
mixed density identities. A charge profile is indexed by the sampling
times. A zero profile makes the two jets identical.
-/
import FH.C86Z_Linear

noncomputable section
namespace FH.C86Z
open Classical FH.W13 FH.W13.Slot MeasureTheory

variable {α X T : Type} {ι Ω : Type*} [Fintype α] [Fintype X] [Fintype T]

/-- A and A' are the jets at the old and shifted sources respectively.
The zero-sum condition concerns the old jet. The shifted one follows by
scalar multiplication. -/
structure Ward (v : T → X → α) (w m : T → ℂ) (A A' : Jet α) : Prop where
  shift : A' = Jet.base (Complex.exp (∑ t, w t * m t)) * A
  charge : ∀ t, Cov (v t) (m t) A

abbrev Fixed (v : T → X → α) (w : T → ℂ) (A A' : Jet α) := Ward v w 0 A A'

variable {v : T → X → α} {w m n : T → ℂ} {A A' B B' : Jet α}

theorem Ward.shifted (h : Ward v w m A A') (t : T) : Cov (v t) (m t) A' := by
  rw [h.shift]; exact (h.charge t).scale _

theorem fixed_iff : Fixed v w A A' ↔ A' = A ∧ ∀ t, ZeroSum (v t) A := by
  have e : Jet.base (1 : ℂ) = (1 : Jet α) := rfl
  constructor
  · intro h
    exact ⟨by simpa [e] using h.shift, h.charge⟩
  · rintro ⟨he, hc⟩
    exact ⟨by simpa [e] using he, hc⟩

theorem Fixed.eq (h : Fixed v w A A') : A' = A := (fixed_iff.mp h).1
theorem Fixed.leg (h : Fixed v w A A') (t : T) : ZeroSum (v t) A := (fixed_iff.mp h).2 t

theorem Ward.zero (v : T → X → α) (w m : T → ℂ) : Ward v w m 0 0 :=
  ⟨(mul_zero _).symm, fun _ => Cov.zero _ _⟩

theorem Fixed.base (v : T → X → α) (w : T → ℂ) (z : ℂ) :
    Fixed v w (Jet.base z) (Jet.base z) :=
  fixed_iff.mpr ⟨rfl, fun _ => ZeroSum.base _ _⟩

theorem Ward.neg (h : Ward v w m A A') : Ward v w m (-A) (-A') :=
  ⟨by rw [h.shift, mul_neg], fun t => (h.charge t).neg⟩

theorem Ward.add (ha : Ward v w m A A') (hb : Ward v w m B B') :
    Ward v w m (A + B) (A' + B') :=
  ⟨by rw [ha.shift, hb.shift, mul_add], fun t => (ha.charge t).add (hb.charge t)⟩

theorem Ward.mul (ha : Ward v w m A A') (hb : Ward v w n B B') :
    Ward v w (m + n) (A * B) (A' * B') := by
  refine ⟨?_, fun t => (ha.charge t).mul (hb.charge t)⟩
  simp only [ha.shift, hb.shift, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Complex.exp_add, Jet.base_product]
  ring

theorem Ward.mul_fixed (ha : Ward v w m A A') (hb : Fixed v w B B') :
    Ward v w m (A * B) (A' * B') := by
  simpa only [add_zero] using ha.mul hb

theorem Ward.scale (z : ℂ) (h : Ward v w m A A') :
    Ward v w m (Jet.base z * A) (Jet.base z * A') := by
  simpa only [zero_add] using Ward.mul (Fixed.base v w z) h

theorem Ward.sum {s : Finset ι} {f g : ι → Jet α} (h : ∀ j ∈ s, Ward v w m (f j) (g j)) :
    Ward v w m (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  refine ⟨?_, fun t => Cov.sum fun j hj => (h j hj).charge t⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => (h j hj).shift

theorem Ward.prod {s : Finset ι} {f g : ι → Jet α} {c : ι → T → ℂ}
    (h : ∀ j ∈ s, Ward v w (c j) (f j) (g j)) :
    Ward v w (∑ j ∈ s, c j) (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]
    exact Fixed.base v w 1
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Fixed.tsum {f g : ι → Jet α} (hs : Summ f) (h : ∀ j, Fixed v w (f j) (g j)) :
    Fixed v w (sumJ f) (sumJ g) := by
  rw [fixed_iff]
  exact ⟨congrArg sumJ (funext fun j => (h j).eq),
    fun t => Cov.tsum hs fun j => (h j).leg t⟩

theorem Ward.integral [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Jet α} (hi : IntJ μ f)
    (h : ∀ᵐ ω ∂μ, Ward v w m (f ω) (g ω)) : Ward v w m (intJ μ f) (intJ μ g) :=
  ⟨intJ_factor hi (h.mono fun _ e => e.shift), fun t => Cov.integral hi (h.mono fun _ e => e.charge t)⟩

theorem Fixed.exp (h : Fixed v w A A') : Fixed v w (expJ A) (expJ A') :=
  fixed_iff.mpr ⟨congrArg expJ h.eq, fun t => (h.leg t).exp⟩

theorem Fixed.residual (h : Fixed v w A A') :
    Fixed v w (1 - expJ (-A)) (1 - expJ (-A')) :=
  fixed_iff.mpr ⟨by rw [h.eq], fun t => (h.leg t).residual⟩

/-- A common exterior charge gives both finite-shift invariance and zero
sums at every slot and every time. Neither conclusion uses A ≠ 0. -/
theorem fixed_ratio {ad : Prop}
    (h : ad → Jet.zeroProbe B ≠ 0 ∧ ∃ m, Ward v w m A A' ∧ Ward v w m B B') :
    Fixed v w (ratioJ ad A B) (ratioJ ad A' B') := by
  rw [fixed_iff]
  constructor
  · refine ratioJ_common (fun e => (h e).1) fun e => ?_
    obtain ⟨m,ha,hb⟩ := (h e).2
    exact ⟨_, by rw [Jet.zeroProbe_base]; exact Complex.exp_ne_zero _, ha.shift, hb.shift⟩
  · intro t
    apply zeroSum_ratioJ
    intro e
    obtain ⟨hd,m,ha,hb⟩ := h e
    exact ⟨hd,m t,ha.charge t,hb.charge t⟩

theorem ward_weight (v : T → X → α) (w : T → ℂ) (p f : α → ℂ) :
    Ward v w (fun t => ∑ x, f (v t x)) (weight f p) (weight f (translate v p w)) :=
  ⟨weight_translate v p f w, fun t => cov_weight (v t) f p⟩

#print axioms Ward.shifted
#print axioms fixed_iff
#print axioms Fixed.eq
#print axioms Fixed.leg
#print axioms Ward.zero
#print axioms Fixed.base
#print axioms Ward.neg
#print axioms Ward.add
#print axioms Ward.mul
#print axioms Ward.mul_fixed
#print axioms Ward.scale
#print axioms Ward.sum
#print axioms Ward.prod
#print axioms Fixed.tsum
#print axioms Ward.integral
#print axioms Fixed.exp
#print axioms Fixed.residual
#print axioms fixed_ratio
#print axioms ward_weight
end FH.C86Z
