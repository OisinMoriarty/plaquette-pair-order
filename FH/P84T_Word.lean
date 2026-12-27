/-
The word comparison at one cut: `WordBound` from a division of the flags
and a contraction of the local window.
-/
import FH.P84T_Contract
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Arena
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.RiskH.Translate hiding sites
open FH.P84A (TemplateT MixT LocalCut Offset shiftT Centered)
open FH.RiskF
open FH.P84R (expW)
variable {c : Arena} {x : V3} {u : ℝ} {Q : Box} {ε : ℝ}
  {e : Option FHG.Flag} {Fo : List FHG.Flag} {Fi : List (Offset × FHG.Flag)} {κ cost : ℝ} {q : ℝ≥0∞}

/-- everything the comparison asks of a cut -/
structure Priced (p : Opened c x u Q) (e : Option FHG.Flag) (Fi : List (Offset × FHG.Flag))
    (Fo : List FHG.Flag) (cost κ : ℝ) (q : ℝ≥0∞) : Prop where
  centered : Centered c.d c.J Q
  rate : 0 ≤ c.g
  even : Even c.d
  loose : Loose c.Φ
  share : Share c.d c.J Q c.Fl Fi Fo
  extra : ∀ F ∈ e, Nested c.d c.J Q 0 F
  charge : c.cost + 6*chargesT c.A (c.window x u) Q +
    3*|c.y.vec 2| * FHG.nFull Q (c.localGraph x u) + fullCharge Q (c.localGraph x u) -
      premiumT (localFlags c.d c.J Fi) ≤ cost + κ
  price : LocalPrice c.P c.H c.g c.y c.Φ Q (c.localGraph x u) (localFlags c.d c.J Fi) e q

namespace Opened

/-- a box inside the cut box is seen by the window of the arena -/
theorem inside_seen (p : Opened c x u Q) {R : Box} (h : Nest Q R) :
    c.A.Covers (c.window x u) R ∧ Labels c.A (c.window x u) c.L R := by
  have mono {v : FHG.Node} (k : v.In R) : v.In Q :=
    ⟨(h.hold k.1).1,h.t0.trans k.2.1,k.2.2.trans h.t1⟩
  have l := p.labels (R:=Q) (fun y hy => RiskF.spot_mono (by linarith [p.fit.low]) (p.fit.close hy))
  exact ⟨fun v k => p.valid.toCut.cover v (mono k),fun i w => l i (w.imp fun _ k => mono k)⟩
end Opened

theorem ask_zero (F : FHG.Flag) : housedFlag (0,F) c.d c.J = F := by
  have a : P84A.spaceT c.d 0 = 0 := by simp [P84A.spaceT]
  have b : P84A.clockT c.J 0 = 0 := by simp [P84A.clockT]
  change relocate (P84A.spaceT c.d 0) (P84A.clockT c.J 0) F = F
  rw [a,b,relocate_zero]

theorem density_path (f : FHG.THist → ℝ≥0∞) (i : PA.KT c.d) (ℓ : List Ev) :
    c.density f i ℓ = expW c.cost * prefac c.G c.g c.y.vec *
      (FHG.weightT c.P c.g c.y c.Φ (path c.d c.J c.G i ℓ) *
        (c.base (path c.d c.J c.G i ℓ) * f (path c.d c.J c.G i ℓ))) := rfl

theorem word_bound (p : Opened c x u Q) (O : Soft ε c.Φ) (m : K.PMeas c.Φ)
    (a : Priced p e Fi Fo cost κ q) : p.WordBound e Fo cost (expE κ * q) := by
  intro L j z n
  let M := c.localGraph x u
  let E := p.valid
  let b := p.remainder Fo cost
  let r := z.wall actual M
  let V := probes c.A c.L c.P c.H Fo (path c.d c.J c.G z.original z.whole)
  let ch := expE (3*chargesT c.A (c.window x u) Q)
  let slack := expE (3*|c.y.vec 2| * FHG.nFull Q M)
  let near := FHG.er (c.g^FHG.nSrc Q M * Real.exp (FHG.edgeX Q 1 M fun _ => c.y.vec))
  let α := expW c.cost * prefac E.toCut.after.graph c.g c.y.vec * slack *
    (heat c.P c.g c.y L * expE (outE c.P c.y c.Φ z) * ch) * V
  let β := α * (expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi)) * q)
  let X : Pay := fun I => oldCell c.P c.g c.y c.Φ z M I *
    localVotes c.P c.H Q r M (localFlags c.d c.J Fi) e I
  have bx : Borel X := fun n k => (cell_borel m _ _ _ _ n k).mul (votes_borel _ _ _ n k)
  have bz : Borel (newCell c.P c.g c.y c.Φ z M) := cell_borel m _ _ _ _
  have adm := p.admitted z n
  have h := p.local_cut
  have hd : 0 < c.d := a.centered.pos
  refine ⟨fun I => α * near * X I,fun I => β * newCell c.P c.g c.y c.Φ z M I,
    fun n k => measurable_const.mul (bx n k),fun n k => measurable_const.mul (bz n k),?_,?_,?_⟩
  · rw [RiskF.mass_mul _ _ bx,RiskF.mass_mul _ _ bz]
    have t := a.price r adm (z.caps actual M ▸ List.Perm.refl _)
    rw [old_kernel z _ e M,new_kernel z M] at t
    have w := mul_le_mul_left' t (expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi)))
    have o : expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi)) *
        expE (-fullCharge Q M + premiumT (localFlags c.d c.J Fi)) = 1 := by
      rw [← expE_add,show fullCharge Q M - premiumT (localFlags c.d c.J Fi) +
        (-fullCharge Q M + premiumT (localFlags c.d c.J Fi)) = 0 by ring]
      simp [expE]
    rw [← mul_assoc,o,one_mul] at w
    calc α * near * mass Q X = α * (near * mass Q X) := mul_assoc _ _ _
      _ ≤ α * (expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi)) *
          (q * mass Q (newCell c.P c.g c.y c.Φ z M))) := mul_le_mul_left' w α
      _ = _ := by unfold β; ac_rfl
  · intro n t f ht v
    have w : newCell c.P c.g c.y c.Φ z M (lst t f) ≠ 0 := right_ne_zero_of_mul v
    have k : Valid Q r FH.Graph.empty (lst t f) := by
      by_contra k
      refine w ?_
      unfold newCell cell wL
      dsimp only
      rw [new_events]
      exact (congrArg (· * twist c.y (lst t f)) (if_neg k)).trans (zero_mul _)
    exact fun y hy => not_not.mp (inside_of_valid k ht y hy)
  · intro I ℓ mix cl
    obtain ⟨g₁,g₂⟩ := cl.generic
    constructor
    · by_cases s0 : c.slice (c.priced e x u Q) Q j ℓ = 0
      · rw [s0]; exact zero_le _
      obtain ⟨i,v,_⟩ := some_word s0
      obtain ⟨_,s⟩ := z.forward h mix g₁ v
      rw [pick_word s.regular v,density_path]
      have wt := weight_old (P:=c.P) (y:=c.y) a.rate O a.loose a.even a.centered E h mix g₁ v
        (z:=z)
      have pf := prefac_cut E.toCut a.rate c.y.vec
      have vote : c.base (path c.d c.J c.G i ℓ) * c.priced e x u Q (path c.d c.J c.G i ℓ) ≤
          V * localVotes c.P c.H Q r M (localFlags c.d c.J Fi) e I := by
        have t1 : c.base (path c.d c.J c.G i ℓ) ≤ V * (Fi.map fun k =>
            probe c.A c.L c.P c.H k.2 (path c.d c.J c.G i ℓ)).prod := by
          refine (a.share.sub (fun F => probe c.A c.L c.P c.H F (path c.d c.J c.G i ℓ))
            fun F => probe_le).trans_eq ?_
          congr 1
          exact congrArg List.prod (List.map_congr_left fun F hF =>
            vote_before (a.share.outer F hF) actual h s mix)
        have t2 : (Fi.map fun k => probe c.A c.L c.P c.H k.2 (path c.d c.J c.G i ℓ)).prod =
            ((localFlags c.d c.J Fi).map fun F => F.prob actual c.P c.H
              ⟨Q,r,M,pack I,false⟩).prod := by
          rw [localFlags,List.map_map]
          refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
          have nk := a.share.inner k hk
          exact (vote_inside nk h (fun R hR => p.inside_seen (nk.nest R hR)) mix g₁ v).trans
            (vote_wall _ _ _)
        have t3 : c.priced e x u Q (path c.d c.J c.G i ℓ) ≤ ask c.P c.H Q r M e (pack I) := by
          refine (mul_le_of_le_one_right' (by unfold check P84R.gate; split <;> simp)).trans_eq ?_
          cases e with
          | none => rfl
          | some F =>
            have nk := a.extra F rfl
            have t := (vote_inside nk h (fun R hR => p.inside_seen (nk.nest R hR)) mix g₁ v).trans
              (vote_wall (z:=z) (P:=c.P) (H:=c.H) _ _ _)
            refine t.trans ?_
            change (housedFlag (0,F) c.d c.J).prob actual c.P c.H _ = _
            rw [ask_zero]
            rfl
        rw [t2] at t1
        refine (mul_le_mul' t1 t3).trans_eq ?_
        exact mul_assoc _ _ _
      refine (mul_le_mul' (mul_le_mul_left' pf (expW c.cost)) (mul_le_mul' wt vote)).trans_eq ?_
      let π := prefac E.toCut.after.graph c.g c.y.vec
      let ν := localVotes c.P c.H Q r M (localFlags c.d c.J Fi) e I
      let υ := oldCell c.P c.g c.y c.Φ z M I
      change expW c.cost * (π * slack * near) *
        (heat c.P c.g c.y L * expE (outE c.P c.y c.Φ z) * ch * υ * (V * ν)) =
        expW c.cost * π * slack * (heat c.P c.g c.y L * expE (outE c.P c.y c.Φ z) * ch) * V *
          near * (υ * ν)
      ac_rfl
    · by_cases s0 : newCell c.P c.g c.y c.Φ z M I = 0
      · rw [s0,mul_zero]; exact zero_le _
      obtain ⟨i,v,s,w⟩ := weight_new (P:=c.P) (y:=c.y) a.rate O a.loose a.even a.centered E h
        mix g₂ s0
      have pk : b.slice (b.test none) Q j ℓ = b.density (b.test none) i ℓ :=
        pick_word (c:=b) s.regular v
      have vote : b.base (path c.d c.J E.toCut.after.graph i ℓ) = V :=
        congrArg List.prod (List.map_congr_left fun F hF =>
          vote_after E (a.share.outer F hF) actual h s mix)
      have dn : b.density (b.test none) i ℓ = expW cost * prefac E.toCut.after.graph c.g c.y.vec *
          (FHG.weightT c.P c.g c.y c.Φ (path c.d c.J E.toCut.after.graph i ℓ) * (V * 1)) := by
        rw [← vote]
        rfl
      change β * _ ≤ expE κ * q * b.slice (b.test none) Q j ℓ
      rw [pk,dn]
      have bill : expW c.cost * slack * ch * ch *
          expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi)) ≤ expE κ * expW cost := by
        change expE c.cost * slack * ch * ch * _ ≤ expE κ * expE cost
        unfold slack ch
        rw [← expE_add,← expE_add,← expE_add,← expE_add,← expE_add]
        refine expE_le ?_
        have := a.charge
        change _ + _ + 3*|c.y.vec 2| * (FHG.nFull Q M:ℝ) + fullCharge Q M - _ ≤ _ at this
        linarith
      let ω := FHG.weightT c.P c.g c.y c.Φ (path c.d c.J E.toCut.after.graph i ℓ)
      let π := prefac E.toCut.after.graph c.g c.y.vec
      calc β * newCell c.P c.g c.y c.Φ z M I
          = (expW c.cost * slack * ch *
              expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi))) * (π * V * q) *
              (heat c.P c.g c.y L * expE (outE c.P c.y c.Φ z) *
                newCell c.P c.g c.y c.Φ z M I) := by unfold β α π; ac_rfl
        _ ≤ (expW c.cost * slack * ch *
              expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi))) * (π * V * q) *
              (ch * ω) := mul_le_mul_left' w _
        _ = (expW c.cost * slack * ch * ch *
              expE (fullCharge Q M - premiumT (localFlags c.d c.J Fi))) * (π * V * q * ω) := by ac_rfl
        _ ≤ (expE κ * expW cost) * (π * V * q * ω) := mul_le_mul_right' bill _
        _ = _ := by unfold π ω; rw [mul_one]; ac_rfl

#print axioms word_bound
end P84T.Arena
