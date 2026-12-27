import FH.P84T_Gather
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Arena
open FH Classical FH.HX.Cu FH.QG.SH.MF
open FH.P84A (TemplateT)
variable {c : Arena} {x : V3} {u : ℝ} {Q : Box}
  {e : Option FHG.Flag} {Fo : List FHG.Flag} {cost : ℝ} {q : ℝ≥0∞}

def priced (c : Arena) (e : Option FHG.Flag) (x : V3) (u : ℝ) (Q : Box) (h : FHG.THist) :=
  c.test e h * c.check x u Q h

namespace Opened
variable (p : Opened c x u Q)

def remainder (Fo : List FHG.Flag) (cost : ℝ) : Arena :=
  ⟨c.P,c.H,c.g,c.y,c.Φ,c.d,c.J,p.valid.toCut.after.graph,p.valid.recut,
    p.valid.toCut.inheritNames c.L,Fo,cost⟩

def times := Wrap.exclusions c.J Q c.G p.valid.toCut.after.graph

def WordBound (e : Option FHG.Flag) (Fo : List FHG.Flag) (cost : ℝ) (q : ℝ≥0∞) :=
  ∀ L j, ∀ z : TemplateT c.d c.J Q c.G L j,
    c.density (c.priced e x u Q) z.original z.whole ≠ 0 →
    Wrap.Piece c.d c.J Q p.times (c.slice (c.priced e x u Q) Q j)
      (fun ℓ => q * (p.remainder Fo cost).slice ((p.remainder Fo cost).test none) Q j ℓ) L

theorem join (r : p.WordBound e Fo cost q) :
    Wrap.Relay c.d c.J Q p.times (c.ledger (c.priced e x u Q))
      (fun ℓ => q * (p.remainder Fo cost).ledger ((p.remainder Fo cost).test none) ℓ) := by
  let b := p.remainder Fo cost
  have hd : 0 < c.d := by have := p.local_cut.place.hd; omega
  have w : c.ledger (c.priced e x u Q) =
      fun ℓ => ∑ j,c.slice (c.priced e x u Q) Q j ℓ :=
    funext fun _ => split_word hd p.local_cut.old Q
  have y : b.ledger (b.test none) = fun ℓ => ∑ j, b.slice (b.test none) Q j ℓ :=
    funext fun _ => split_word (c:=b) hd p.local_cut.new Q
  intro L _
  rw [w,y]
  refine Wrap.gather (X:=fun j => c.slice (c.priced e x u Q) Q j)
    (Y:=fun j => b.slice (b.test none) Q j) (q:=q) fun j => ?_
  by_cases a : ∀ I ℓ, P84A.MixT c.d c.J Q L I ℓ → Wrap.Clean c.J p.times ℓ →
      c.slice (c.priced e x u Q) Q j ℓ = 0
  · exact Wrap.zero_piece a
  push_neg at a
  obtain ⟨I,ℓ,m,k,t⟩ := a
  obtain ⟨i,v,n⟩ := some_word t
  exact r L j ⟨I,ℓ,i,m,v,k.generic.1⟩ n

theorem reassemble (m : K.PMeas c.Φ) (r : p.WordBound e Fo cost q) :
    c.single e x u Q ≤ q * (p.remainder Fo cost).total none := by
  let b := p.remainder Fo cost
  have a : P84R.TM c.d c.J c.G (c.priced e x u Q) :=
    (c.test_meas e).mul (c.check_meas x u Q)
  have y := b.ledger_borel m (b.test_meas none)
  have t := Wrap.transfer p.local_cut.place (p.join r) Wrap.small
    (c.ledger_borel m a) (fun n f => measurable_const.mul (y n f))
  rw [c.mass_value m a,RiskF.mass_mul _ q y] at t
  change _ ≤ q * mass (FHG.tbox b.d b.J) _ at t
  rw [b.mass_value m (b.test_meas none)] at t
  exact t

#print axioms join
#print axioms reassemble
end Opened
end P84T.Arena
