/-
A state with a physical folded graph and persistent edge names. The old
score only uses centre locations, the edge count and the two flag lists.
The price uses a separate compatible view for every read.
-/
import FH.P84R_Parameters
import FH.P84T_Admit
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (ZT Fld)
attribute [local irreducible] FHG.cps
variable {q : World} {G : FHG.Graph} {F : FHG.Flag} {Fl Fa R : List FHG.Flag}
    {L J : ℕ}

theorem folded_dom (a : P84T.Fold L J G) (i : Fin G.N) :
    Dom L J (FHG.pt (G.node i)) := by
  obtain ⟨s,b,c⟩ := a.dom i
  rw [R4.mem_bx] at s
  simp only [Dom,FHG.pt]
  exact ⟨by exact_mod_cast s.1.1,by exact_mod_cast s.1.2,
    by exact_mod_cast s.2.1,by exact_mod_cast s.2.2,b,c⟩

def folded (a : P84T.Fold L J G) : Network L J where
  G := G
  A := G
  n := G.E
  loc e := FHG.pt (G.node (G.edge e).tl)
  dom _ := folded_dom a _
  bare := no_edges a.live

structure Stage (q : World) where
  G : FHG.Graph
  A : P84T.Fold q.L q.J G
  N : P84T.Names G
  Fl : List FHG.Flag
  R : List FHG.Flag
  valid : q.live (folded A)
  ok : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl
  sep : Retained q.L q.J q.ρ q.P.K R

namespace Stage
variable (a : Stage q)

def state : State q := ⟨folded a.A,a.Fl,a.R,a.valid,a.ok,a.sep⟩
def f := a.R.length
def Before : Stage q → Stage q → Prop := InvImage State.Before state
def ctx (Fs : List FHG.Flag) : P84T.Arena :=
  ⟨q.P,⊤,0,Fld.zero,q.Φ,q.L,q.J,a.G,a.A,a.N,Fs++a.R,q.price a.G.E Fs⟩
def amount := (a.ctx a.Fl).total none
def limit := budget amount f Before a

theorem before_wf (q : World) : WellFounded (@Before q) :=
  InvImage.wf _ (State.before_wf q)

theorem expressed : a.amount = expW (q.price a.G.E a.Fl) *
    ZT q.P 0 Fld.zero q.Φ q.L q.J a.G
      (P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R)) := by
  simp only [amount,ctx,P84T.Arena.total,P84T.Arena.val,P84T.Arena.base,
    P84T.Arena.test,mul_one]

theorem finite (h : q.finite) (a : Stage q) : a.amount ≠ ⊤ := by
  rw [a.expressed]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (World.integral h _ _ (fun _ => P84T.probes_le))

theorem bare (z : a.G.E = 0) (k : a.Fl = []) (l : a.R = []) : a.amount = q.Z := by
  have g := no_edges a.A.live z
  rw [a.expressed]
  rw [k,l,List.nil_append,show q.price a.G.E [] = 0 by simp [World.price,premium,z],
    expW_zero,one_mul]
  change ZT q.P 0 Fld.zero q.Φ q.L q.J a.G (fun _ => 1) = _
  rw [g]
  rfl

theorem terminal_zero (h : a.state.Terminal) (z : a.f = 0) : a.amount = q.Z := by
  have l := List.length_eq_zero_iff.mp z
  refine a.bare ?_ ?_ l
  · by_contra j
    refine h.2 ⟨0,Nat.pos_of_ne_zero j⟩ ?_
    simp [Far,state,l]
  by_contra j
  obtain ⟨e,k⟩ := List.exists_mem_of_ne_nil _ j
  exact h.1 e k (by simp [Far,state,l])

theorem strip (p : (F::Fa).Perm a.Fl) :
    a.amount = expW (F.r^(3/2:ℝ)) * (a.ctx Fa).total (some F) := by
  have m : premium a.Fl = F.r^(3/2:ℝ) + premium Fa := (p.map _).sum_eq.symm
  have e : q.price a.G.E a.Fl = F.r^(3/2:ℝ) + q.price a.G.E Fa := by
    unfold World.price
    rw [m]
    ring
  have s : ∀ h, (a.ctx a.Fl).base h * (a.ctx a.Fl).test none h =
      (a.ctx Fa).base h * (a.ctx Fa).test (some F) h := by
    intro h
    have w : P84T.probes a.A a.N q.P ⊤ a.Fl h =
        P84T.probe a.A a.N q.P ⊤ F h * P84T.probes a.A a.N q.P ⊤ Fa h :=
      (p.map _).prod_eq.symm
    simp only [ctx,P84T.Arena.test,P84T.Arena.base,mul_one,P84T.probes,
      List.map_append,List.prod_append]
    unfold P84T.probes at w
    rw [w]
    ac_rfl
  unfold amount P84T.Arena.total P84T.Arena.val
  rw [funext s,← mul_assoc,expW_add]
  change expW (q.price a.G.E a.Fl) * _ = _
  rw [e]
  rfl

def add (s : Fa.Sublist a.Fl) {x : V3} {v : ℝ}
    (sp : Far q.L q.J a.R x (30*q.ρ)) (d : Dom q.L q.J x)
    (hi : v ≤ q.ρ) (lo : q.ρ < q.P.K*v) : Stage q :=
  ⟨a.G,a.A,a.N,Fa,fresh x v::a.R,a.valid,restricted a.ok s,a.sep.add sp d hi lo⟩

theorem retain (s : Fa.Sublist a.Fl) {x : V3} {v : ℝ}
    (sp : Far q.L q.J a.R x (30*q.ρ)) (d : Dom q.L q.J x)
    (hi : v ≤ q.ρ) (lo : q.ρ < q.P.K*v) :
    (a.ctx Fa).total (some (fresh x v)) = (a.add s sp d hi lo).amount := by
  have w : ∀ h, (a.ctx Fa).base h * (a.ctx Fa).test (some (fresh x v)) h =
      ((a.add s sp d hi lo).ctx Fa).base h * ((a.add s sp d hi lo).ctx Fa).test none h := by
    intro h
    simp only [add,ctx,P84T.Arena.base,P84T.probes,List.map_append,List.prod_append,
      P84T.Arena.test,mul_one,List.map_cons,List.prod_cons]
    ac_rfl
  unfold P84T.Arena.total P84T.Arena.val
  rw [funext w]
  rfl

#print axioms folded_dom
#print axioms before_wf
#print axioms expressed
#print axioms finite
#print axioms terminal_zero
#print axioms strip
#print axioms retain
end Stage
end FH.P84R
