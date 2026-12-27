/-
The exterior class of the restricted (C12) at rate zero. A history is Fine
at rate g if its free clocks are simple and, when g = 0, it has no free pin.
v27 l. 994 and l. 1156 use only pin number m = 0 at g = 0. The torus laws,
the exterior laws and the cube kernels at rate g are all supported by this
class, and the kernels at rate g keep a record in or out of it.
For g > 0 the class is the old one (fine_pos).
-/
import FH.General_Kernel
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
variable {P : Params} {g : ℝ} {ω : Hs d} {e : ExB d J} {Q : Box} {G : Finset (MkB d J)}

/-- at rate zero there is no free pin -/
def Bare (g : ℝ) (ω : Hs d) : Prop :=
  g = 0 → ∀ (t : ℝ) (e : EvT d), (t,.inl e) ∈ acs ω → e.1.isPin = false

def Fine (g : ℝ) (ω : Hs d) : Prop := Simple ω ∧ Bare g ω

omit [NeZero d] in
theorem Fine.simple [NeZero d] (h : Fine g ω) : Simple ω := h.1

theorem fine_pos (h : g ≠ 0) : Fine g ω ↔ Simple ω :=
  ⟨fun a => a.1,fun a => ⟨a,fun z => (h z).elim⟩⟩

theorem Bare.of_sub {η : Hs d} (h : Bare g ω)
    (s : ∀ t (a : EvT d), (t,.inl a) ∈ acs η → (t,.inl a) ∈ acs ω) : Bare g η :=
  fun z t a m => h z t a (s t a m)

theorem Bare.ms (g : ℝ) : MeasurableSet {ω : Hs d | Bare g ω} := by
  refine hs_set fun c => ?_
  have eq : {t : Fin c.1 → ℝ | (⟨c,t⟩ : Hs d) ∈ {ω | Bare g ω}} =
      {_t | g = 0 → ∀ (i : Fin c.1) (e : EvT d), c.2.2 i = .inl e → e.1.isPin = false} := by
    ext t
    constructor
    · exact fun h z i e hi => h z (t i) e (mem_acs'.mpr ⟨i,Prod.ext rfl hi⟩)
    · intro h z v e hv
      obtain ⟨i,hi⟩ := mem_acs'.mp hv
      exact h z i e (Prod.mk.inj hi).2
  rw [eq]
  exact MeasurableSet.const _

theorem Fine.ms (g : ℝ) : MeasurableSet {ω : Hs d | Fine g ω} := mand Simple.ms (Bare.ms g)

theorem Fine.ext (h : Fine g ω) (Q : Box) (G : Finset (MkB d J)) :
    Fine g (extC Q ω G).2.2.1 :=
  ⟨Apart.ext h.1 Q G,h.2.of_sub fun _ _ m => ((ext_acs (e:=extC Q ω G) rfl).mp m).1⟩

theorem Fine.star (h : Fine g e.2.2.1) (Q : Box) : Fine g (R6.star Q e) := by
  refine ⟨Apart.star h.1 Q,h.2.of_sub fun t a ha => (acs_star.mp ha).resolve_right ?_⟩
  intro hu
  obtain ⟨x,_,hx⟩ := mem_usl.mp hu
  simp [uac] at hx

theorem am_pin {a : EvT d} (h : a.1.isPin = true) : am P 0 (.inl a) = 0 := by
  obtain ⟨a,_⟩ := a
  cases a with
  | move => cases h
  | pin => simp [am,amplitude]

/-- a positive weight at rate g excludes free pins when g = 0 -/
theorem bare_of (h : (∏ i, am P g (ω.1.2.2 i)) ≠ 0) : Bare g ω := by
  rintro rfl t a m
  by_contra q
  obtain ⟨i,hi⟩ := mem_acs'.mp m
  apply h
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [(Prod.mk.inj hi).2]
  exact am_pin (Bool.eq_true_of_not_eq_false q)

theorem bare_law (P : Params) (g : ℝ) (G : Finset (MkB d J)) :
    ∀ᵐ ω ∂muB P J g G, Bare g ω.1 := by
  classical
  apply ae_from_lint (Bare.ms g)
  rw [PD.muB_lint P g G (H:={ω : Hs d | ¬ Bare g ω}.indicator 1)
    (measurable_one.indicator (Bare.ms g).compl)]
  refine Finset.sum_eq_zero fun α _ => ENNReal.tsum_eq_zero.mpr fun n =>
    Finset.sum_eq_zero fun ev _ => ?_
  rw [setLIntegral_congr_fun (g:=fun _ => 0) (AR.simp_meas n J) fun t _ => ?_]
  · simp
  · split_ifs
    · by_cases h : (∏ i, am P g ((PD.hc (unB G) α ev t).1.2.2 i)) = 0
      · rw [h]; simp [er]
      · rw [Set.indicator_of_notMem (not_not.mpr (bare_of h)),mul_zero]
    · rfl

theorem fine_law (P : Params) (g : ℝ) (G : Finset (MkB d J)) :
    ∀ᵐ ω ∂muB P J g G, Fine g ω.1 := (law P g G).and (bare_law P g G)

/-- the exterior law at rate zero has no free pins: the restriction is void
wherever Part C integrates the exterior -/
theorem fine_exterior (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) :
    ∀ᵐ e ∂rhoC P g Q G, Fine g e.2.2.1 := by
  classical
  refine (exterior P g Q G).and ?_
  unfold rhoC
  rw [ae_withDensity_iff (Xd_meas P g Q)]
  refine ae_of_all _ fun e hX => ?_
  have hA : Aok Q J e := by by_contra q; exact hX (if_neg q)
  rw [Xd,if_pos hA] at hX
  have hp : (∏ i, if inA Q J ((R6.star Q e).2 i,(R6.star Q e).1.2.2 i) then 1 else
      am P g ((R6.star Q e).1.2.2 i)) ≠ 0 := by
    intro z
    apply hX
    unfold Dou
    rw [z]
    simp [er]
  rintro rfl t a m
  by_contra q
  obtain ⟨i,hi⟩ := mem_acs'.mp (acs_star (Q:=Q).mpr (.inl m))
  apply hp
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hi,if_neg (hA.1.out _ m),(Prod.mk.inj hi).2]
  exact am_pin (Bool.eq_true_of_not_eq_false q)

theorem din_bare {c : Lin Q J d} {ts : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (ts i))
    (he : Bare g e.2.2.1) (hD : Din P g Q J (glu Q G e c ts) ≠ 0) :
    Bare g (glu Q G e c ts) := by
  classical
  rintro rfl t a m
  by_contra q
  rcases mem_glu.mp m with h|h
  · exact q (he rfl t a h)
  obtain ⟨j,hj,ha⟩ := in_Il h
  obtain ⟨i,hi⟩ := mem_acs'.mp m
  apply hD
  have hA : inA Q J (t,(.inl a : Ac d)) := by
    have hs := c.2.2 j
    rw [ha] at hs
    exact ⟨hj ▸ ht j,hs⟩
  have z : (∏ i, if inA Q J ((glu Q G e c ts).2 i,(glu Q G e c ts).1.2.2 i) then
      am P 0 ((glu Q G e c ts).1.2.2 i) else 1) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi,if_pos hA,(Prod.mk.inj hi).2]
    exact am_pin (Bool.eq_true_of_not_eq_false q)
  unfold Din
  rw [z]
  simp [er]

theorem bare_iff (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ ω ∂kerC P g Q G e, Bare g ω.1 ↔ Bare g e.2.2.1 := by
  classical
  have mp : MeasurableSet {ω : Hs d | Bare g ω ↔ Bare g e.2.2.1} :=
    miff (Bare.ms g) (MeasurableSet.const _)
  apply ae_from_lint mp
  rw [ker_lint P g Q G e (H:={ω : Hs d | ¬ (Bare g ω ↔ Bare g e.2.2.1)}.indicator 1)
    (measurable_one.indicator mp.compl)]
  split_ifs with hR
  · refine ENNReal.tsum_eq_zero.mpr fun c => ?_
    rw [setLIntegral_congr_fun (g:=fun _ => 0) (Ti_meas Q _) fun t ht => ?_]
    · simp
    · unfold Kf
      split_ifs with q
      · by_cases hD : Din P g Q J (glu Q G e c t) = 0
        · rw [hD,zero_mul]
        · rw [Set.indicator_of_notMem (not_not.mpr
            ⟨fun h => h.of_sub fun _ _ m => mem_glu.mpr (.inl m),
              fun h => din_bare ht.2 h hD⟩),mul_zero]
      · rfl
  · rfl

/-- the kernels at rate g keep a record in or out of the class -/
theorem fine_iff (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ ω ∂kerC P g Q G e, Fine g ω.1 ↔ Fine g e.2.2.1 := by
  filter_upwards [simple_iff P g Q G e,bare_iff P g Q G e] with ω h1 h2
  exact and_congr h1 h2

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.fine_law
#print axioms FH.RiskH.NP.General.fine_exterior
#print axioms FH.RiskH.NP.General.fine_iff
