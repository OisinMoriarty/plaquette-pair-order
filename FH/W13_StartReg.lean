/-
FH.W13_StartReg. Regularity and legality of the probed primary family; `Start` for the torus.
-/
import FH.W13_StartJ
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
local notation "𝐘" => Ysy b ε hor d

theorem y_meas {γ : Type*} [MeasurableSpace γ] {f : (𝐘).Ω → γ}
    (h : ∀ c, Measurable fun u : Fin c.1 → ℝ => f ⟨c,u⟩) : Measurable f :=
  fun s hs => MeasurableSpace.measurableSet_iInf.2 fun c => h c hs

theorem path_split {ι : Type*} [Fintype ι] (z : ℂ) (f : T → Pl d → ℂ) (a : ι → ℂ) (g : ι → E → ℂ) (p) :
    pathJ (T := T) (X := Pl d) z f a g p = Jet.base z * pathJ (T := T) (X := Pl d) 1 f a g p := by
  have h1 : (Jet.base 1 : Jet (Coord T (Pl d) E)) = 1 := map_one Jet.scalar
  unfold pathJ
  rw [h1, one_mul]

theorem path_coord' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {f : Ω → T → Pl d → ℂ} {g : Ω → ι → E → ℂ}
    (a : ι → ℂ) (hf : ∀ t x, Measurable fun w => f w t x) (hg : ∀ i e, Measurable fun w => g w i e) :
    Jet.Coord fun w => pathJ (T := T) (X := Pl d) 1 (f w) a (g w) 0 := by
  have a1 : Jet.Coord fun w => FH.C86Z.expJ (linear (exposure (E := E) (f w))) := by
    refine Jet.Coord.exp (linear_coord ?_)
    rintro (⟨t,x⟩ | e)
    · exact hf t x
    · exact measurable_const
  have a2 : ∀ i, Jet.Coord fun w => linear (eventOnly (T := T) (X := Pl d) (g w i)) := by
    intro i
    refine linear_coord ?_
    rintro (z | e)
    · exact measurable_const
    · exact hg i e
  have e1 : ∀ w, pathJ (T := T) (X := Pl d) 1 (f w) a (g w) 0 =
      FH.C86Z.expJ (linear (exposure (E := E) (f w))) * ∏ i, (Jet.base (a i) + linear (eventOnly (T := T) (X := Pl d) (g w i))) := by
    intro w
    have h1 : (Jet.base 1 : Jet (Coord T (Pl d) E)) = 1 := map_one Jet.scalar
    unfold pathJ FH.C86Z.weight eventJ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.exp_zero, h1, one_mul]
  simp only [e1]
  exact a1.mul (Jet.Coord.prod _ fun i _ => (Jet.Coord.const _).add (a2 i))

theorem failed_meas (c : (𝐘).Disc) (x : Pl d) :
    Measurable (Function.uncurry fun (u : Fin c.1 → ℝ) t => C86B.failedQ b ε hor (⟨c,u⟩ : (𝐘).Ω) x t) := by
  have m : Measurable fun p : (Fin c.1 → ℝ) × ℝ => (fun i => decide (p.1 i ≤ p.2) : Fin c.1 → Bool) := by
    refine measurable_pi_lambda _ fun i => measurable_to_bool ?_
    have : (fun p : (Fin c.1 → ℝ) × ℝ => decide (p.1 i ≤ p.2)) ⁻¹' {true} = {p | p.1 i ≤ p.2} := by ext p; simp
    rw [this]
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  let F : (Fin c.1 → Bool) → ℝ := fun s => C86B.residual b
    (stk c.2.1 c.2.2 (Finset.univ.filter fun i => s i = true).card (x : Sl d))
  have e : (Function.uncurry fun (u : Fin c.1 → ℝ) t => C86B.failedQ b ε hor (⟨c,u⟩ : (𝐘).Ω) x t) =
      fun p => F fun i => decide (p.1 i ≤ p.2) := by
    funext p
    simp only [F, Function.uncurry, C86B.failedQ, stt, Nt, decide_eq_true_eq]
  rw [e]
  exact (measurable_of_finite F).comp m

theorem extra_meas {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (c : (𝐘).Disc) (t : T) (x : Pl d) :
    Measurable fun u : Fin c.1 → ℝ => r.read t (C86B.failedQ b ε hor (⟨c,u⟩ : (𝐘).Ω) x) := by
  have h1 := failed_meas (b := b) (ε := ε) (hor := hor) c x
  have h2 : ∀ (u : Fin c.1 → ℝ) (s : ℝ), |C86B.failedQ b ε hor (⟨c,u⟩ : (𝐘).Ω) x s| ≤ 6 := fun u s => C86B.failed_bound b ε hor _ _ _
  exact hp.readm _ h1 h2 t

/-- the probe factor of a marked configuration, without its coefficient -/
def probeJ (r : Readout J T) (τ : ℝ → (𝐘).V → E → ℂ) (θ : (𝐘).Ω) : Jet (Coord T (Pl d) E) :=
  pathJ (ι := Fin θ.1.1) 1 (fun t x => r.read t (C86B.failedQ b ε hor θ x))
    (fun i => FH.C86Z.Physical.factor b ε hor d 0 (θ.1.2.1 i)) (fun i => τ (θ.2 i) (θ.1.2.1 i)) 0

theorem probe_meas {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) : Jet.Coord (probeJ r τ) := by
  intro s
  refine y_meas fun c => ?_
  have h1 := extra_meas hp c
  have h2 : ∀ (i : Fin c.1) (e : E), Measurable fun u : Fin c.1 → ℝ => τ (u i) (c.2.1 i) e :=
    fun i e => (hp.vertm _ e).comp (measurable_pi_apply i)
  exact path_coord' (Ω := Fin c.1 → ℝ) (ι := Fin c.1)
    (f := fun u t x => r.read t (C86B.failedQ b ε hor (⟨c,u⟩ : (𝐘).Ω) x))
    (g := fun u i => τ (u i) (c.2.1 i)) (fun i => FH.C86Z.Physical.factor b ε hor d 0 (c.2.1 i)) h1 h2 s

theorem primary_split {κ : ℝ} {r : Readout J T} {τ : ℝ → (𝐘).V → E → ℂ} (a : (init b ε P hor d J κ).ι) (γ G θ s) :
    ((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s =
      Jet.base (((init b ε P hor d J κ).lab a).f γ G θ s (turn 1)) * probeJ r τ θ.1 :=
  path_split _ _ _ _ _

theorem primary_reg (hD : D.Good) (e0 : 0 < ε) (hd : Even d) (h4 : 4 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (a : (init b ε P hor d J κ).ι) :
    LabReg (M := pmC d J P hor) (mGB d J) agB ((primaryJ b ε P hor d J κ r τ 0).lab a) := by
  letI : MeasurableSpace (ML (pmC d J P hor)) := mGB d J
  have ok := ok5C hD b e0 P hor hd h4 hκ (le_refl (1/8 : ℝ)) 0 a
  obtain ⟨gd,h1,h2,h3⟩ := ok.gd
  obtain ⟨h,hm,he⟩ := h2 (turn 1)
  refine ⟨gd,h1,⟨fun q => Jet.base (h q) * probeJ r τ q.2.1.1,?_,fun θ hθ s hs γ G => ?_⟩,fun θ hθ s hs p q hpq => ?_⟩
  · refine (Jet.Coord.base hm).mul ?_
    exact Jet.Coord.via (probe_meas hp) (measurable_fst.comp (measurable_fst.comp measurable_snd)) fun _ => rfl
  · rw [primary_split]
    congr 2
    exact he θ hθ s hs γ G
  · rw [primary_split, primary_split]
    congr 2
    exact (h3 θ hθ s hs).1 p q (turn 1) hpq

theorem primary_legal {κ : ℝ} {r : Readout J T} {τ : ℝ → (𝐘).V → E → ℂ} (a : (init b ε P hor d J κ).ι) :
    Legal (M := pmC d J P hor) (Spn (famC (F0B b ε P hor d J κ 0))) ((primaryJ b ε P hor d J κ r τ 0).lab a) := by
  intro γ G θ s h
  have hf : ((init b ε P hor d J κ).lab a).f γ G θ s (turn 1) ≠ 0 := by
    intro h0
    apply h
    rw [primary_split, h0]
    rw [show (Jet.base 0 : Jet (Coord T (Pl d) E)) = 0 from map_zero Jet.scalar, zero_mul]
  have k := FH.CN.spn_lokS (famC (F0B b ε P hor d J κ 0)) (fun a => inferInstanceAs (IsEmpty Empty)) a
  exact ⟨k.1 γ G θ s _ hf,k.2 γ G θ s _ hf⟩

/-- **the start of the recursion for the actual primary family** -/
theorem start (hD : D.Good) (e0 : 0 < ε) (hd : Even d) (h4 : 4 ≤ d) {κ : ℝ} (hκ : 1/2 ≤ κ)
    {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) :
    Start (M := pmC d J P hor) (mGB d J) (Spn (famC (F0B b ε P hor d J κ 0))) agB κ (B0 B) (primaryJ b ε P hor d J κ r τ 0) :=
  ⟨primary_proj b ε P hor d J κ r τ, primary_reg hD e0 hd h4 (by linarith) hp, primary_legal, primary_bound hD hp hκ⟩

#print axioms start
end FH.W13.Phys
