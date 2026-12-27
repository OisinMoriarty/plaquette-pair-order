/-
H.4 and H.8 on the same physical jets. The z probe of a link in the time
window (k, k + s t] multiplies an ordinary event by 1 + i z j and a failed
vertex entry by the same factor, with j the actual flow of C86F_Letters.
Further probes (a, l) may be present with arbitrary slopes. The first
derivatives of the starting data in v and z are the real primitives of
C86P_Primitive. No integrability is used.
-/
import FH.C86F_Slope
import FH.C86F_MatchStage
import FH.C86P_Primitive
import FH.C86Z_Torus
import FH.C86F_Bound

noncomputable section
namespace FH.C86F.Physical
open Classical MeasureTheory Filter FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13
open FH.C86Z FH.C86P FH.C86F

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {κ : ℝ} {T E : Type} [Fintype T] [Fintype E]

/-- Probe labels besides the density: z at a sample time and a link, and
any further finite family. -/
abbrev Aux (T : Type) (d : ℕ) (E : Type) := (T × Link d) ⊕ E

def window (k : ℕ) (r u : ℝ) : Prop := (k : ℝ) < u ∧ u ≤ k + r

/-- Times of a cell, read as samples on [0, J]. -/
def times (k : ℕ) (hk : k < J) (s : T → ℝ) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) : Readout J T :=
  Readout.sample (fun t => k + s t) fun t =>
    ⟨add_nonneg (Nat.cast_nonneg k) (hs t).1,
      (add_le_add_left (hs t).2 _).trans (by exact_mod_cast hk)⟩

/-- Slope of the ordinary event factor 1 + i z j + (others). -/
def ordSlope (k : ℕ) (s : T → ℝ) (ρ : ℝ → Ac d → E → ℂ) : ℝ → Ac d → Aux T d E → ℂ :=
  fun u a => Sum.elim
    (fun e => Complex.I * ((if window k (s e.1) u then C86B.move a e.2 else 0 : ℝ) : ℂ)) (ρ u a)

/-- The selected flow of a nonzero entry. A zero entry stays zero under the
probes and gets slope zero, so that the l1 bound holds at every vertex. -/
def flowJ (b : SBas D) (ε : ℝ) (hor : Bool) (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) (e : Link d) : ℝ :=
  if sit b (FHG.tor d) (v.1.mat D ε hor) v.2.2 v.2.1 = 0 then 0 else C86B.vertexJ b ε hor h₂ v e

theorem flow_mass (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (h₂ : 2 ≤ d)
    (v : (Ysy b ε hor d).V) : ∑ e, |flowJ b ε hor h₂ v e| ≤ (v.1.deg : ℝ) / 2 := by
  by_cases h : sit b (FHG.tor d) (v.1.mat D ε hor) v.2.2 v.2.1 = 0
  · simp only [flowJ, if_pos h, abs_zero, Finset.sum_const_zero]
    positivity
  · simp only [flowJ, if_neg h]
    have hh := current_bound hD h
    rw [← Equiv.sum_comp (FH.P.lkB d h₂)] at hh
    exact hh

/-- Slope of the affine factor of a vertex: the entry times i j. A skew
entry vanishes at the origin, and its slope with it. -/
def verSlope (b : SBas D) (ε : ℝ) (hor : Bool) (h₂ : 2 ≤ d) (k : ℕ) (s : T → ℝ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : ℝ → (Ysy b ε hor d).V → Aux T d E → ℂ :=
  fun u v => Sum.elim
    (fun e => C86Z.Physical.factor b ε hor d 0 v * (Complex.I *
      ((if window k (s e.1) u then flowJ b ε hor h₂ v e.2 else 0 : ℝ) : ℂ))) (τ u v)

/-- The jet coordinate of the real channel x or e at the sample t. The
time field is the argument of the primitive which it is compared with. -/
def pick (i : Fin 4) (t : T) (u : ℝ) :
    HI.Site d ⊕ Link d → Pick (Coord T (Pl d) (Aux T d E)) (HI.Site d) (Link d)
  | .inl x => ⟨i, C86Z.density t (vP d x), .inl x, u⟩
  | .inr e => ⟨i, .inr (.inl (t,e)), .inr e, u⟩

theorem sum_window {n : ℕ} (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (u c : Fin n → ℝ) (q : Fin n → Prop) :
    (∑ i, if q i then (if window k r (u i) then c i else 0) else 0) =
      (∑ i, if q i ∧ u i ≤ k + r then c i else 0) - ∑ i, if q i ∧ u i ≤ k then c i else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hq : q i
  · by_cases h : (k : ℝ) < u i
    · simp [window, hq, h, not_le.mpr h]
    · have h' := not_lt.mp h
      simp [window, hq, h, h', h'.trans (le_add_of_nonneg_right hr)]
  · simp [hq]

theorem sum_all {n : ℕ} (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (u c : Fin n → ℝ) :
    (∑ i, if window k r (u i) then c i else 0) =
      (∑ i, if u i ≤ k + r then c i else 0) - ∑ i, if u i ≤ k then c i else 0 := by
  simpa only [if_true, true_and] using sum_window k hr u c fun _ => True

omit [Fintype T] [Fintype E] in
theorem ordinary_slope (k : ℕ) (s : T → ℝ) (ρ : ℝ → Ac d → E → ℂ) (Q : Box) (J : ℕ) (ω : Hs d)
    (j : Fin ω.1.1) (t : T) (e : Link d) :
    C86Z.Physical.ordinary d J (ordSlope k s ρ) Q ω j (.inl (t,e)) =
      1 * (Complex.I * ((if inA Q J (ω.2 j,ω.1.2.2 j) then
        (if window k (s t) (ω.2 j) then C86B.move (ω.1.2.2 j) e else 0) else 0 : ℝ) : ℂ)) := by
  unfold C86Z.Physical.ordinary
  generalize ω.1.2.2 j = c
  by_cases hA : inA Q J (ω.2 j,c)
  · rw [if_pos hA, if_pos hA, one_mul]
    cases c with
    | inl a => rfl
    | inr a =>
      change (0 : ℂ) = _
      simp [C86B.move]
  · rw [if_neg hA, if_neg hA]
    simp

variable (i : Fin 4) (k : ℕ) (hk : k < J) (s : T → ℝ) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1)
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h₂ : 2 ≤ d)

/-- The interior jet against the proxy path and its free events. -/
theorem inside_leg (Q : CbB d J) (γ : HB d J) (t : T) (a : HI.Site d ⊕ Link d) :
    Fits (pick (E := E) i t (s t) a)
      ((C86Z.Physical.inside P hor d J (times k hk s hs) (ordSlope k s ρ) 0).wi Q γ)
      (First.weight 1 (C86B.cellB (C86B.proxy Q.1 J γ.1) k, C86B.cellC (C86B.freeC Q.1 J γ.1) k)) := by
  refine FactorLeg.fits ?_ (by simp [C86Z.Physical.inside])
  rcases a with x | e
  · exact FactorLeg.density i t (vP d x) _ _ _ _
  · have h := FactorLeg.current (T := T) (X := Pl d) i (.inl (t,e) : Aux T d E) 1
      (fun t x => (times k hk s hs).read t (C86B.proxy Q.1 J γ.1 x)) (fun _ => 1)
      (C86Z.Physical.ordinary d J (ordSlope k s ρ) Q.1 γ.1)
      (fun j => if inA Q.1 J (γ.1.2 j,γ.1.1.2.2 j) then
        (if window k (s t) (γ.1.2 j) then C86B.move (γ.1.1.2.2 j) e else 0) else 0)
      (fun j => ordinary_slope k s ρ Q.1 J γ.1 j t e)
    beta_reduce at h
    rw [sum_window k (hs t).1] at h
    exact h

theorem input_fits (t : T) (u : ℝ) (Y : Cube.Law (pmC d J P hor) (HI.Site d) (Link d))
    (hY : ∀ Q e γ G, (∀ x, (Y.proxy Q e γ G).1 x u = C86B.cellB (C86B.proxy Q.1 J γ.1) k x (s t)) ∧
      ∀ i, (Y.proxy Q e γ G).2 i u = C86B.cellC (C86B.freeC Q.1 J γ.1) k i (s t))
    (a : HI.Site d ⊕ Link d) :
    InputFits (pick (E := E) i t u a)
      (C86Z.Physical.inside P hor d J (times k hk s hs) (ordSlope k s ρ) 0) Y := by
  intro Q e _ G
  refine Eventually.of_forall fun γ => ?_
  have h := inside_leg (P := P) (hor := hor) i k hk s hs ρ Q γ t a
  rcases a with x | l
  · refine ⟨h.base, h.leg.trans ?_⟩
    simp only [Pick.value, pick, First.dir_weight, one_smul, (hY Q e γ G).1]
  · refine ⟨h.base, h.leg.trans ?_⟩
    simp only [Pick.value, pick, First.dir_weight, one_smul, (hY Q e γ G).2]

/-- The starting family against the failed-site primitive. At a skew vertex
both sides vanish. -/
theorem start_leg (hD : D.Good) (a : (C86Z.Physical.init b ε P hor d J κ).ι)
    (γ : HB d J) (G) (θ) (z) (t : T) (c : HI.Site d ⊕ Link d) :
    Fits (pick (E := E) i t (s t) c)
      (((C86Z.Physical.primaryJ b ε P hor d J κ (times k hk s hs) (verSlope b ε hor h₂ k s τ) 0).lab a).val γ G θ z)
      (First.weight (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ z 0).re
        (C86P.Physical.init b ε P hor d J κ h₂ k a γ G θ z)) := by
  by_cases h0 : ((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ z (C86Z.Physical.turn 1) = 0
  · have hz : ((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ z 0 = 0 := by
      rw [← C86Z.Physical.turn_zero, C86Z.Physical.entry_turn, h0, zero_mul]
    have hj : ((C86Z.Physical.primaryJ b ε P hor d J κ (times k hk s hs)
        (verSlope b ε hor h₂ k s τ) 0).lab a).val γ G θ z = 0 := by
      simp only [C86Z.Physical.primaryJ, h0, path_zero]
    rw [hj, hz, Complex.zero_re]
    have hw : First.weight 0 (C86P.Physical.init b ε P hor d J κ h₂ k a γ G θ z) = 0 := by
      apply First.ext <;> simp
    rw [hw]
    exact Fits.zero _
  have hv : ∀ j e, flowJ b ε hor h₂ (θ.1.1.2.1 j) e = C86B.vertexJ b ε hor h₂ (θ.1.1.2.1 j) e := by
    intro j e
    have hp : C86B.Visible (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (κ := κ) ⟨a,θ⟩ :=
      ⟨γ,G,z,_,h0⟩
    exact if_neg (hp.data.2 j)
  refine FactorLeg.fits ?_ ?_
  · rcases c with x | e
    · exact FactorLeg.density i t (vP d x) _ _ _ _
    · have h := FactorLeg.current (T := T) (X := Pl d) i (.inl (t,e) : Aux T d E)
        (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ z (C86Z.Physical.turn 1))
        (fun t x => (times k hk s hs).read t (C86B.extra (b := b) (ε := ε) (P := P) (hor := hor)
          (d := d) (J := J) (κ := κ) ⟨a,θ⟩ x))
        (fun i => C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 i))
        (fun i => verSlope b ε hor h₂ k s τ (θ.1.2 i) (θ.1.1.2.1 i))
        (fun j => if window k (s t) (θ.1.2 j) then
          flowJ b ε hor h₂ (θ.1.1.2.1 j) e else 0)
        (fun j => rfl)
      simp only [hv] at h
      beta_reduce at h
      rw [sum_all k (hs t).1] at h
      exact h
  · refine (C86Z.Physical.primary_proj b ε P hor d J κ (times k hk s hs) (verSlope b ε hor h₂ k s τ) a γ G θ z).trans ?_
    exact Complex.ext rfl (C86P.Physical.realStart b ε P hor d J κ hD a γ G θ z)

theorem start_fits (hD : D.Good) (t : T) (u : ℝ)
    (Z : Cube.Marks (HI.Site d) (Link d) (C86Z.Physical.init b ε P hor d J κ))
    (hZ : ∀ a γ G θ z, (∀ x, (Z a γ G θ z).1 x u = (C86P.Physical.init b ε P hor d J κ h₂ k a γ G θ z).1 x (s t)) ∧
      ∀ i, (Z a γ G θ z).2 i u = (C86P.Physical.init b ε P hor d J κ h₂ k a γ G θ z).2 i (s t))
    (c : HI.Site d ⊕ Link d) :
    StartFits (pick (E := E) i t u c)
      (C86Z.Physical.primaryJ b ε P hor d J κ (times k hk s hs) (verSlope b ε hor h₂ k s τ) 0) Z := by
  intro a γ G θ z
  have h := start_leg i k hk s hs τ h₂ hD a γ G θ z t c
  rcases c with x | l
  · refine ⟨h.base, h.leg.trans ?_⟩
    simp only [Pick.value, pick, Cube.primitive, First.dir_weight, Prod.smul_fst, Pi.smul_apply, (hZ a γ G θ z).1]
  · refine ⟨h.base, h.leg.trans ?_⟩
    simp only [Pick.value, pick, Cube.primitive, First.dir_weight, Prod.smul_snd, Pi.smul_apply, (hZ a γ G θ z).2]

#print axioms flow_mass
#print axioms inside_leg
#print axioms input_fits
#print axioms start_leg
#print axioms start_fits
end FH.C86F.Physical
