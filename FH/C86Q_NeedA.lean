/-
C86Q_NeedA. The concrete probe windows of H.4 at one link and one cell, and
the additions to FH/W13_Interface.lean which the concrete path law needs.

STATUS: DEFINITIONS ONLY. The propositions `Measured`, `Located`, `EffInt`,
`Exact` and `H8u` ARE INPUT AND NOT PROVED HERE. They are hypotheses of
FH/C86Q_Law.lean. Why each is needed:
* `Measured`  Law.wf asks for measurable primitives. group A of H.13 (modules W13_*, W13L_*)'s induction has
             it (`PotReg`, clause `pr` of W13_Stages.Inv), its interface not.
* `Located`  H9 and H8 bound the functions which cover ONE cell z; W_{a_i} is
             the sum over ALL functions. A function whose support misses the
             cell of the probe must have no derivative there.
* `EffInt`   H7 compares with `effJ`, a Bochner integral; without
             integrability it may be the junk value 0.
* `Exact`    H7 with the jet of the exact trace tied to numbers E, the same
             for all partitions of the cell (operator side, group C of H.13 (modules Q84_*, V84*)).
* `H8u`      H8 with f chosen before the probe family. Not used for `Law`;
             the corrections in `Field` are bounded by one Book.
-/
import FH.C86Q_Events
import FH.D84P_Probe

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {d : ℕ} [NeZero d]

/-- 1 if the event is an ordinary move on the bond i -/
def onLink (i : Link d) : Ac d → ℝ
  | .inl ⟨.move x h _ _ _ _,_⟩ => if i = ((vP d).symm (tp d x), !h) then 1 else 0
  | _ => 0

/-- The a couplings: u at an ordinary event, w at a nonzero entry of a vertex
(failed visits). They are data here: the operator side (`Exact`) has to be
stated with the same ones. Those of z are `move` and `flowJ`; the l probe is
1 on the ordinary moves of its bond and 0 at every vertex. -/
structure Couplings (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] where
  u : Ac d → Link d → ℝ
  w : (Ysy b ε hor d).V → Link d → ℝ
  u_le : ∀ a i, |u a i| ≤ 2 * onLink i a
  w_le : ∀ v, ∑ i, |w v i| ≤ 2 * (1 + (v.1.deg : ℝ))

variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- channels: 0 is a, 1 is z, 2 is l -/
def chO : Fin 3 → Ac d → Link d → ℝ := ![q.u, C86B.move, fun a i => onLink i a]
def chW : Fin 3 → (Ysy b ε hor d).V → Link d → ℝ := ![q.w, C86F.Physical.flowJ b ε hor h₂, fun _ _ => 0]

/-- the indicator of (k+s, k+t] in the channel c on the bond i -/
def win (k : ℕ) (s t : ℝ) (c : Fin 3) (i : Link d) : Slope b ε hor d where
  o u a := if (k:ℝ) + s < u ∧ u ≤ k + t then chO q c a i else 0
  w u v := if (k:ℝ) + s < u ∧ u ≤ k + t then chW q h₂ c v i else 0

/-- a finite family of windows in the cell k, with phases -/
structure Wins (d : ℕ) (E : Type) where
  lo : E → ℝ
  hi : E → ℝ
  ch : E → Fin 3
  li : E → Link d
  ph : E → ℂ

variable {E : Type}

def Wins.O (F : Wins d E) (k : ℕ) : ℝ → Ac d → E → ℂ :=
  fun u a e => F.ph e * ((win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).o u a : ℂ)
def Wins.V (F : Wins d E) (k : ℕ) : ℝ → (Ysy b ε hor d).V → E → ℂ :=
  fun u v e => C86Z.Physical.factor b ε hor d 0 v *
    (F.ph e * ((win q h₂ k (F.lo e) (F.hi e) (F.ch e) (F.li e)).w u v : ℂ))

/-- the physical phases: i for a and z, 1 for l -/
def phase (c : Fin 3) : ℂ := if c = 2 then 1 else Complex.I

/-- all three channels on one bond, imaginary phases: for the variation -/
def Wins.vary (n : ℕ) (x : ℕ → ℝ) (i : Link d) : Wins d (Fin n × Fin 3) :=
  ⟨fun e => x e.1, fun e => x (e.1+1), fun e => e.2, fun _ => i, fun _ => Complex.I⟩

/-- one channel on all bonds, physical phases: for H.10 -/
def Wins.part (n : ℕ) (x : ℕ → ℝ) (c : Fin 3) : Wins d (Fin n × Link d) :=
  ⟨fun e => x e.1, fun e => x (e.1+1), fun _ => c, fun e => e.2, fun _ => phase c⟩

/-! ### additions to the interface -/

/-- the refined cell of the first site of i and the unit time cell k -/
def cel {J : ℕ} (i : Link d) (k : Fin J) : RC d J := ((vP d i.fst,k),none)

/-- slots of one and of two first derivatives -/
def one (e : E) : Slot (C86Z.Coord Empty (Pl d) E) := Function.update Slot.vacant 0 (some (.inr e))
def duo (e e' : E) : Slot (C86Z.Coord Empty (Pl d) E) := Function.update (one e) 1 (some (.inr e'))

section need
variable (b ε) (P : Params) (hor d) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)

/-- INPUT (in group A of H.13 (modules W13_*, W13L_*)'s induction as `PotReg.meas`). -/
def Measured {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∀ a, Jet.Coord fun γ : HB d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a γ ∅

/-- INPUT. A function which does not cover the cell of a window has no
derivative in it, of any order. -/
def Located : Prop :=
  ∀ {E : Type} [Fintype E] (F : Wins d E) (k : Fin J) (e : E), 0 ≤ F.lo e → F.hi e ≤ 1 →
    ∀ a, cel (F.li e) k ∉ (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a →
      ∀ γ G (u : Slot (C86Z.Coord Empty (Pl d) E)), (∃ j, u j = some (.inr e)) →
        (Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).val a γ G u = 0

/-- the integrand of `Interface.effJ` -/
def effI {E : Type} [Fintype E] (F : Wins d E) (k : ℕ) (γ : HB d J) : Jet (C86Z.Coord Empty (Pl d) E) :=
  Interface.wholeJ d J (noRead J) (F.O q h₂ k) γ *
    expJ ((Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).on Finset.univ γ ∅)

/-- INPUT. -/
def EffInt {E : Type} [Fintype E] (F : Wins d E) (k : ℕ) : Prop :=
  IntJ (muB P J 0 ∅) (effI b ε hor d q h₂ P J c R₀ N F k)

/-- INPUT. H7 for every partition of the cell k, with an exact jet whose first
l derivative and second derivatives in one direction w are the numbers E. -/
def Exact (k : ℕ) (η : ℝ) (X : HR.D84P.Responses d) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ) (δ : ℝ), HR.Path.Part n x δ → ∀ ch : Fin 3,
    ∃ Z : Jet (C86Z.Coord Empty (Pl d) (Fin n × Link d)),
      Interface.H7 b ε P hor d J c R₀ (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) N η Z ∧
      (ch = 2 → ∀ i, ∑ m, Z (one (m,i)) = (Interface.Zeff b ε P hor d J c R₀ N * X.one i : ℝ)) ∧
      ∀ (w : Link d → ℝ) (m : Fin n), ∑ i, ∑ j, (w i * w j : ℝ) * Z (duo (m,i) (m,j)) =
        (Interface.Zeff b ε P hor d J c R₀ N *
          (if ch = 2 then X.count w (x m) (x (m+1)) else X.signed (decide (ch = 0)) w (x m) (x (m+1))) : ℝ)

/-- INPUT. (H8) with bounds f that do not depend on the probe family. -/
def H8u (B : ℝ) : Prop := ∃ f : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → ℝ,
  (∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ B →
      ∀ a ω G, ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G).mass ≤ f a) ∧
  ∀ (k i : ℕ) (z : RC d J) (S : Finset (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι),
    FH.B86T.Large (FH.B86T.jetC c.Cv k) (67+9+k) c.ν R₀ →
    (∀ a ∈ S, i ≤ (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.gen a ∧
      z ∈ (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) →
    ∑ a ∈ S, (1 + (pmC d J P hor).diam ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a))^k * f a ≤
      FH.HR.dlt (FH.B86T.jetC c.Cv k) 67 c.ν c.ϱ R₀ i k
end need
end FH.C86Q
