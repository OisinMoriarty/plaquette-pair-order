/-
Retained-failure states on a long torus. The graph used for reading caps
can be specified independently of the torus graph, allowing intermediate
caps to keep their original positions. The initial state is exactly the
anchored record and the charge in FHGR.U.X.Rules10.
-/
import FH.P84R_Select
import FH.P84R_Distance
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (ZT Zper Fld)
variable {L J : ℕ} {G : FHG.Graph} {F : FHG.Flag} {Fl Fa R : List FHG.Flag}
    {r₀ rm ρ : ℝ}

structure Network (L J : ℕ) where
  G : FHG.Graph
  A : FHG.Graph
  n : ℕ
  loc : Fin n → V3
  dom : ∀ i, Dom L J (loc i)
  bare : n = 0 → G = .empty

theorem no_edges (h : FHGR.U.NoIso G) (z : G.E = 0) : G = .empty := by
  have n : G.N = 0 := by
    by_contra hn
    obtain ⟨e,_⟩ := h ⟨0,Nat.pos_of_ne_zero hn⟩
    have := e.isLt
    omega
  cases G with
  | mk N nodes E edges =>
    change N = 0 at n
    change E = 0 at z
    subst N E
    rw [Subsingleton.elim nodes Fin.elim0,Subsingleton.elim edges Fin.elim0]
    rfl

theorem node_dom (h : FHG.GraphOkT L J G) (i : Fin G.N) :
    Dom L J (FHG.pt (G.node i)) := by
  obtain ⟨a,b,c⟩ := h.dom i
  simp only [FHG.tbox,Box.sites,Finset.mem_product,Finset.mem_Ico,zero_add] at a
  simp only [Dom,FHG.pt]
  exact ⟨by exact_mod_cast a.1.1,by exact_mod_cast a.1.2,
    by exact_mod_cast a.2.1,by exact_mod_cast a.2.2,b,c⟩

def initial (h : FHGR.U.GraphOkT L J G) : Network L J where
  G := G
  A := FHG.liftG L J G
  n := G.E
  loc e := FHG.pt (G.node (G.edge e).tl)
  dom _ := node_dom h.toGraphOkT _
  bare := no_edges h.noiso

structure World where
  P : Params
  rk : RankRule
  Φ : FHG.MPot
  L : ℕ
  J : ℕ
  Λ : ℝ
  r₀ : ℝ
  rm : ℝ
  ρ : ℝ
  D : ℝ
  live : Network L J → Prop

def World.Z (q : World) := FHG.Zper q.P 0 Fld.zero q.Φ q.L q.J
def premium (Fl : List FHG.Flag) := (Fl.map fun F => F.r ^ (3/2:ℝ)).sum

def World.price (q : World) (k : ℕ) (Fl : List FHG.Flag) :=
  -(q.Λ*k - 1*premium Fl)

def World.ctx (q : World) (N : Network q.L q.J) (Fl R : List FHG.Flag) : Context :=
  ⟨q.P,⊤,0,Fld.zero,q.Φ,q.L,q.J,N.G,N.A,q.rk,Fl++R,q.price N.n Fl⟩

def World.raw (q : World) (G : FHG.Graph) (Fl : List FHG.Flag) :=
  FHG.er (Real.exp (-(q.Λ*G.E - 1*(Fl.map fun F => F.r ^ (3/2:ℝ)).sum))) *
    ZT q.P 0 Fld.zero q.Φ q.L q.J G
      (fun h => (Fl.map fun F => F.probR q.P ⊤ (h.rec' (T.pull q.rk))).prod)

structure State (q : World) where
  net : Network q.L q.J
  Fl : List FHG.Flag
  R : List FHG.Flag
  valid : q.live net
  ok : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl
  sep : Retained q.L q.J q.ρ q.P.K R

variable {q : World}

theorem restricted (a : FHG.FlagsOkT r₀ rm L J Fl) (s : Fa.Sublist Fl) :
    FHG.FlagsOkT r₀ rm L J Fa :=
  ⟨fun i h => a.scale i (s.subset h),fun i h => a.dom i (s.subset h),
    fun i h => a.emb i (s.subset h),a.disj.sublist s,fun i h => a.law i (s.subset h)⟩

namespace State
def f (a : State q) := a.R.length
def ctx (a : State q) (Fs : List FHG.Flag) := q.ctx a.net Fs a.R
def amount (a : State q) := (a.ctx a.Fl).total none

def root (h : FHGR.U.GraphOkT q.L q.J G) (v : q.live (initial h))
    (k : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl) : State q :=
  ⟨initial h,Fl,[],v,k,Retained.empty ..⟩

theorem original (h : FHGR.U.GraphOkT q.L q.J G) (v : q.live (initial h))
    (k : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl) :
    (root h v k).amount = q.raw G Fl := by
  change expW (q.price G.E Fl) *
    ZT q.P 0 Fld.zero q.Φ q.L q.J G
      (fun x => flags q.P ⊤ (T.pull q.rk) (FHG.liftG q.L q.J G) (Fl++[]) x * 1) = _
  rw [List.append_nil]
  unfold World.raw FHG.ZT
  simp only [flags,mul_one]
  rfl

theorem bare (a : State q) (z : a.net.n = 0) (k : a.Fl = []) (l : a.R = []) :
    a.amount = q.Z := by
  have g := a.net.bare z
  simp [amount,ctx,World.ctx,Context.total,Context.val,Context.base,Context.test,flags,
    k,l,z,g,World.price,premium,expW_zero,World.Z,FHG.Zper]

theorem strip (a : State q) (p : (F::Fa).Perm a.Fl) :
    a.amount = expW (F.r^(3/2:ℝ)) * (a.ctx Fa).total (some F) := by
  have m : premium a.Fl = F.r^(3/2:ℝ) + premium Fa := (p.map _).sum_eq.symm
  have e : q.price a.net.n a.Fl = F.r^(3/2:ℝ) + q.price a.net.n Fa := by
    unfold World.price
    rw [m]
    ring
  have s : ∀ h, (a.ctx a.Fl).base h * (a.ctx a.Fl).test none h =
      (a.ctx Fa).base h * (a.ctx Fa).test (some F) h := by
    intro h
    have w : flags q.P ⊤ (T.pull q.rk) a.net.A a.Fl h =
        F.probR q.P ⊤ (recordAt h (T.pull q.rk) a.net.A) *
          flags q.P ⊤ (T.pull q.rk) a.net.A Fa h := (p.map _).prod_eq.symm
    simp only [ctx,World.ctx,Context.test,Context.base,mul_one,flags,List.map_append,
      List.prod_append]
    unfold flags at w
    rw [w]
    ac_rfl
  unfold amount Context.total Context.val
  rw [funext s,← mul_assoc,expW_add]
  change expW (q.price a.net.n a.Fl) * _ = _
  rw [e]
  rfl

def add (a : State q) (s : Fa.Sublist a.Fl) {x : V3} {v : ℝ}
    (sp : Far q.L q.J a.R x (30*q.ρ)) (d : Dom q.L q.J x)
    (hi : v ≤ q.ρ) (lo : q.ρ < q.P.K*v) : State q :=
  ⟨a.net,Fa,fresh x v::a.R,a.valid,restricted a.ok s,a.sep.add sp d hi lo⟩

theorem retain (a : State q) (s : Fa.Sublist a.Fl) {x : V3} {v : ℝ}
    (sp : Far q.L q.J a.R x (30*q.ρ)) (d : Dom q.L q.J x)
    (hi : v ≤ q.ρ) (lo : q.ρ < q.P.K*v) :
    (a.ctx Fa).total (some (fresh x v)) = (a.add s sp d hi lo).amount := by
  have w : ∀ h, (a.ctx Fa).base h * (a.ctx Fa).test (some (fresh x v)) h =
      ((a.add s sp d hi lo).ctx Fa).base h * ((a.add s sp d hi lo).ctx Fa).test none h := by
    intro h
    simp only [add,ctx,World.ctx,Context.base,flags,List.map_append,List.prod_append,
      Context.test,mul_one,List.map_cons,List.prod_cons]
    ac_rfl
  unfold Context.total Context.val
  rw [funext w]
  rfl

#print axioms original
#print axioms bare
#print axioms strip
#print axioms retain
end State
end FH.P84R
