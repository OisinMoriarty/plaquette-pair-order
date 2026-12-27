/-
FH.PB_F0: the starting family of FH.PA_F0 on the repaired path model `pmB`. The measures, the constants `Γ_Z` and the coefficients `f0` are those of FH.PA_F0; changed: the markers are those of FH.PB_PM; a coefficient is zero for auxiliary data `θ` that are not
marked configurations with footprint in `Z` (they have probability zero, but Definition C.3 asks its clauses for every `θ`: for `FH.PA.F0` a mark of such a `θ` lies outside `S_Z`, so the clause `inside` fails).
PROVED: `F0B_prob`, `F0B_le` ((C3) with `k_Z`), `F0B_diff`, `F0B_inside`. No axioms, no `sorry`.
-/
import FH.PB_PM
open MeasureTheory FH.C FH.AR FH.HI FH.PA
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PB
section clocks
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}

/-- The event clock avoids the integer planes. -/
def NoTicks (ω : Y.Ω) : Prop := ∀ i n, ω.2 i ≠ (n : ℕ)

omit [LinearOrder S] [Fintype S] in
theorem noTicks_meas (Y : Sys S) : MeasurableSet {ω : Y.Ω | NoTicks ω} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun c => ?_
  change MeasurableSet {u : Fin c.1 → ℝ | ∀ i n, u i ≠ (n : ℕ)}
  refine measurableSet_setOf.mpr (Measurable.forall fun i => Measurable.forall fun n => ?_)
  have m : Measurable fun u : Fin c.1 → ℝ => u i := measurable_pi_apply _
  exact measurableSet_setOf.mp ((measurableSet_eq_fun m measurable_const).compl)

open Classical in
/-- At a time-plane event the upper convention reads the outgoing failed state.
Only these auxiliary edge and station marks depend on the convention. -/
def orient (θ : Y.Ω × Bool) : Y.Ω × Bool :=
  (θ.1, if NoTicks θ.1 then θ.2 else true)

omit [LinearOrder S] [Fintype S] in
theorem orient_meas (Y : Sys S) : Measurable (orient (Y:=Y)) := by
  exact measurable_fst.prodMk
    (Measurable.ite (measurable_fst (noTicks_meas Y)) measurable_snd measurable_const)

omit [LinearOrder S] [Fintype S] in
theorem orient_regular (θ : Y.Ω × Bool) (hc : (orient θ).2 = false) : NoTicks θ.1 := by
  by_contra h
  simp [orient,h] at hc

omit [LinearOrder S] [Fintype S] in
theorem orient_fixed (θ : Y.Ω × Bool) (h : NoTicks θ.1) : orient θ = θ := by
  simp [orient,h]

end clocks
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
open Classical in
/-- **the mark list `G_Z(θ)`** of Lemma B.2 -/
def mkB (θ : 𝐘.Ω × Bool) : Finset (MkB d J) :=
  let ω := θ.1
  let src (k : Fin ω.1.1) (x : Sl d) : ℤ := (ω.1.2.1 k).1.src
  let lv (k : Fin ω.1.1) : ℤ := lvl θ.2 (ω.2 k)
  let dnp (k : Fin ω.1.1) (x : Sl d) : ℤ := (b.prox ((ω.1.2.1 k).2.2 x)).n - (b.prox ((ω.1.2.1 k).2.1 x)).n - src k x
  let dna (k : Fin ω.1.1) (x : Sl d) : ℤ := b.nu' ((ω.1.2.1 k).2.2 x) - b.nu' ((ω.1.2.1 k).2.1 x) - src k x
  let st (x : Sl d) (j : ℤ) : RC d J := ((x, tj J (j - 1)), some 2)
  (Finset.univ.biUnion fun k : Fin ω.1.1 => if h : 0 < ω.2 k ∧ ω.2 k < J then (𝐘.X (ω.1.2.1 k).1).biUnion fun x =>
    -- the unit, its station, the spokes between them
    {.un x ⟨ω.2 k, h⟩ (b.prox ((ω.1.2.1 k).2.1 x)) (b.prox ((ω.1.2.1 k).2.2 x)) (src k x), .ps x (tj J (lv k))} ∪
    ((Finset.range (max 1 (dnp k x).natAbs)).biUnion fun l => {.ed (cellR (x, ω.2 k)) (3 * k, x, l) true, .ed (st x (lv k)) (3 * k, x, l) false}) ∪
    -- the spatial edges of the letter: heads at its first site, traces on the bonds inside `X` at the level
    (if ∀ x' ∈ 𝐘.X (ω.1.2.1 k).1, x ≤ x' then (Finset.range (flw d (𝐘.X (ω.1.2.1 k).1) (dna k) + (𝐘.X (ω.1.2.1 k).1).card - 1)).image fun l => .ed (st x (lv k)) (3 * k + 1, x, l) true else ∅) ∪
    ((Finset.univ : Finset (Fin 2 × Bool)).filter fun p => (nxt (x, tj J (lv k)) (Fin.castSucc p.1)).1 ∈ 𝐘.X (ω.1.2.1 k).1).image fun p =>
      .ed ((x, tj J (lv k - if p.2 then 1 else 0)), some (Fin.castSucc p.1)) (3 * k + 1, x, 0) false
    else ∅) ∪
  -- vertical steps of the failed wires; a null tether when the charge is zero
  (Finset.univ.biUnion fun c : Sl d × Fin J => let o := stt ω (if θ.2 then ((c.2 : ℕ) : ℝ) else ((((c.2 : ℕ) + 1) % J : ℕ) : ℝ)) c.1
    if o = none then ∅ else {.ps c.1 c.2, .ps c.1 (tj J ((c.2 : ℕ) + 1))} ∪
      (Finset.range (max 1 (Dfl b o).natAbs)).biUnion fun l => {.ed (c, none) (2, c.1, l) true, .ed (st c.1 (c.2 : ℕ)) (2, c.1, l) false, .ed (st c.1 ((c.2 : ℕ) + 1)) (2, c.1, l) false})
/-- `θ` is a marked configuration with footprint in `Z` -/
def cfg (Z : Finset (Sl d × Fin J)) (θ : 𝐘.Ω) : Prop := Valid true θ ∧ θ.2 ∈ Simp θ.1.1 J ∧ foot 1 J θ ⊆ Z
open Classical in
/-- **the starting family**: connected footprints with `0 < Γ_Z < ∞`; `m_Z = |Z|`, `b_Z = 𝖠_Z = Γ_Z`, no flags -/
def F0B (κ g : ℝ) : Fam (pmB d P hor J) g where
  ι := {Z : Finset (Sl d × Fin J) // Z.Nonempty ∧ FH.A.Hist.CConn (cadj (nbS d) J true) Z ∧ GZ b ε P hor d J κ Z ≠ 0 ∧ GZ b ε P hor d J κ Z ≠ ⊤}
  lab Z := { S := SZr d J Z.1
             m := Z.1.card
             Θ₀ := 𝐘.Ω × Bool
             π₀ := (piZ 𝐘 (P.τ * P.μ) κ 18 1 (gtF D ε) J Z.1).prod ((2 : ℝ≥0∞)⁻¹ • Measure.count)
             marks := fun θ => (mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J Z.1
             nF := Empty
             x := Empty.elim
             r := Empty.elim
             f := fun ω _ θ _ y => if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 y else 0
             A := (GZ b ε P hor d J κ Z.1).toReal }
theorem F0B_prob (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) : IsProbabilityMeasure ((F0B b ε P hor d J κ g).lab Z).π₀ := F0_prob b ε P hor d J κ g Z
theorem F0B_inside (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) (θ) : ∀ z ∈ ((F0B b ε P hor d J κ g).lab Z).marks θ, (pmB d P hor J).mcell z ∈ ((F0B b ε P hor d J κ g).lab Z).S := by
  classical
  intro z hz; exact (Finset.mem_filter.1 hz).2
theorem F0B_le (hτ : 0 < D.τ) (hg : 0 ≤ D.g) (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) (ω G θ s) {y : C.Fld} (hy : ‖y‖ ≤ ysF) :
    ‖((F0B b ε P hor d J κ g).lab Z).f ω G θ s y‖ ≤ ((F0B b ε P hor d J κ g).lab Z).A * Real.exp (-(κ * kZ 18 1 J Z.1 θ.1)) := by
  classical
  show ‖(if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 y else 0)‖ ≤ (GZ b ε P hor d J κ Z.1).toReal * _
  split_ifs
  · exact f0_le b ε P hor d J hτ hg ω.1 θ.1 hy
  · rw [norm_zero]; positivity
theorem F0B_diff (κ g : ℝ) (Z : (F0B b ε P hor d J κ g).ι) (ω G θ s) : Differentiable ℂ (((F0B b ε P hor d J κ g).lab Z).f ω G θ s) := by
  classical
  by_cases h : cfg b ε hor d J Z.1 θ.1
  · have : ((F0B b ε P hor d J κ g).lab Z).f ω G θ s = f0 b ε P hor d J κ Z.1 ω.1 θ.1 := by funext y; exact if_pos h
    rw [this]; exact f0_diff b ε P hor d J ω.1 θ.1
  · have : ((F0B b ε P hor d J κ g).lab Z).f ω G θ s = fun _ => 0 := by funext y; exact if_neg h
    rw [this]; exact differentiable_const _
end FH.PB
#print axioms FH.PB.F0B_prob
#print axioms FH.PB.F0B_inside
#print axioms FH.PB.F0B_le
#print axioms FH.PB.F0B_diff
