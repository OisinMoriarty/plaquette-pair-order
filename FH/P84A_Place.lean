/-
Coordinates and graph hypotheses for a local cut on the torus, allowing both temporal and spatial seams.
-/
import FH.SH_MNode
import FH.T_Transl
import FH.G_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

/-- Lower inclusive and upper exclusive, also for negative representatives. -/
def reduceTime (J : ℕ) (t : ℝ) := t - ⌊t / J⌋ * (J:ℝ)

def reduceUnit (d : ℕ) (u : Unit1) : Unit1 := ⟨redT d u.x,u.a,u.a'⟩

def reduceTimed (d J : ℕ) (a : Timed) : Timed :=
  ⟨reduceTime J a.t,a.us.map (reduceUnit d),a.pin⟩

def reduceFree (d : ℕ) : FreeEvent → FreeEvent
  | .move x hr a b a' b' => .move (redT d x) hr a b a' b'
  | .pin x a b => .pin (redT d x) a b

def reduceEv (d J : ℕ) (y : Ev) : Ev := (reduceTime J y.1,reduceFree d y.2)

def physical (G : FHG.Graph) : List Timed :=
  (List.finRange G.N).filterMap fun v => (G.node v).timed?

def interior (V : Box) (A : FHG.Graph) := nodes V (FH.T.tG A)

def capping (rk : FHG.RankRule) (V : Box) (A : FHG.Graph) :=
  (FHG.capsOf rk V A).map toT

structure Place (d J : ℕ) (V : Box) : Prop where
  hd : 2 ≤ d
  hJ : 0 < J
  l1 : V.L1 < d
  l2 : V.L2 < d
  short : V.len < J
  sites : ∀ x ∈ V.sites, -(d:ℤ) ≤ x.1 ∧ x.1 < 2*d ∧ -(d:ℤ) ≤ x.2 ∧ x.2 < 2*d
  lo : -(J:ℝ) ≤ V.t0
  hi : V.t1 < 2*J

/-- Site-specific distinctness permits simultaneous prescribed nodes at different sites. -/
structure Based (d J : ℕ) (G : FHG.Graph) : Prop where
  dom : ∀ v, (G.node v).site ∈ (FHG.tbox d 1).sites ∧ 0 ≤ (G.node v).time ∧ (G.node v).time < J
  dist : ∀ v v', v ≠ v' → (G.node v).isPhys = true → (G.node v').isPhys = true →
    (G.node v).site = (G.node v').site → (G.node v).time ≠ (G.node v').time

/-- The lower face may contain exterior nodes. The upper face must avoid them. -/
def Apart (d J : ℕ) (V : Box) (K : List Timed) :=
  ∀ p ∈ K, ∀ u ∈ p.us, ∀ x ∈ V.sites, redT d x = u.x →
    ∀ k : ℤ, ¬ (V.t0 < p.t + k * J ∧ p.t + k * J ≤ V.t1)

def Internal (V : Box) (U : List Timed) :=
  ∀ p ∈ U, (V.t0 < p.t ∧ p.t < V.t1) ∧ ∀ u ∈ p.us, u.x ∈ V.sites

structure LocalCut (d J : ℕ) (V : Box) (rk : FHG.RankRule)
    (G A H : FHG.Graph) (K : List Timed) : Prop where
  place : Place d J V
  old : Based d J G
  new : Based d J H
  before : (physical G).Perm (K ++ (interior V A).map (reduceTimed d J))
  after : (physical H).Perm (K ++ (capping rk V A).map (reduceTimed d J))
  outside : Apart d J V K
  caps : Internal V (capping rk V A)

/-- This predicate depends only on the reduced list and the cut, for use in a shuffle. -/
def InCut (d J : ℕ) (V : Box) (t : ℝ) (e : FreeEvent) :=
  ∃ y : Ev, inP V y.1 y.2 ∧ reduceEv d J y = (t,e)

structure MixT (d J : ℕ) (V : Box) (L I ℓ : List Ev) : Prop where
  order : Srt ℓ
  inner_order : Srt I
  free : ∀ y ∈ L, ¬ InCut d J V y.1 y.2
  kept : ∀ y ∈ I, inP V y.1 y.2
  perm : ℓ.Perm (L ++ I.map (reduceEv d J))

/-- The generic exclusion of finitely many event times. -/
structure Generic (J : ℕ) (V : Box) (G : FHG.Graph) (ℓ : List Ev) : Prop where
  range : ∀ y ∈ ℓ, 0 < y.1 ∧ y.1 < J
  upper : ∀ y ∈ ℓ, y.1 ≠ reduceTime J V.t1
  node : ∀ y ∈ ℓ, ∀ p ∈ physical G, y.1 ≠ p.t

theorem interior_in (V : Box) (A : FHG.Graph) : Internal V (interior V A) :=
  fun _ hp => ⟨node_t hp,node_o hp⟩

theorem physical_eq (h : FHG.THist) : physical h.G = h.nodes := rfl

theorem reduceTime_rng (hJ : 0 < J) (t : ℝ) : 0 ≤ reduceTime J t ∧ reduceTime J t < J := by
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  have f := (le_div_iff₀ j).mp (Int.floor_le (t/J))
  have g := (div_lt_iff₀ j).mp (Int.lt_floor_add_one (t/J))
  unfold reduceTime
  constructor <;> linarith

theorem reduceTime_add (hJ : 0 < J) (t : ℝ) (k : ℤ) :
    reduceTime J (t + k*J) = reduceTime J t := by
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  unfold reduceTime
  rw [add_div,mul_div_cancel_right₀ _ j.ne',Int.floor_add_intCast]
  push_cast
  ring

theorem reduceTime_id (h : 0 ≤ t ∧ t < J) : reduceTime J t = t := by
  have j : (0:ℝ) < J := h.1.trans_lt h.2
  have f : ⌊t/J⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg h.1 j.le, by push_cast; rw [div_lt_iff₀ j]; linarith⟩
  simp [reduceTime,f]

theorem reduceTime_iff (hJ : 0 < J) :
    reduceTime J t = reduceTime J s ↔ ∃ k : ℤ, t = s + k * J := by
  constructor
  · intro e
    refine ⟨⌊t/J⌋-⌊s/J⌋,?_⟩
    unfold reduceTime at e
    push_cast
    linarith
  · rintro ⟨k,rfl⟩
    exact reduceTime_add hJ _ _

#print axioms reduceTime_rng
#print axioms reduceTime_add
#print axioms reduceTime_id
#print axioms reduceTime_iff
#print axioms interior_in
#print axioms physical_eq
end FH.P84A
