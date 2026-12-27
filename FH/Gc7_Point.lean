/-
FH.Gc7_Point. The actual G.7 comparison conditional on the local potential difference.
-/
import FH.Gc7_Walls
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}
variable [FHGR.U.Item3]
open FHGR.U.X

/-- The precise output with c₁' = 1 at a single wall. -/
def Point (rk : FHG.RankRule) (M : FHG.Model) (F : FHG.Fix3) (q : FHG.Par)
    (μ m : ℝ) (j : ℕ) (y : FHG.Fld) (g u C : ℝ) (Q : Box) (lam : Record) (ext : FHG.ExtM) :=
  let P := FHG.prm M F q μ m
  let g' := gOf (er (Real.log (1/g)-1))
  let Zr := FHG.Zo P g' 0 (FHG.Pref M F q μ u) ext Q lam
  E (-(1/8*(u^(-P.δ)*TT P (FHGR.Hof g) u))) * Zr ≤ FHGR.Zact M F q μ m j y g ext Q lam ∧
  ∀ G Fl e, Tst7 rk M F q μ m (q.Λ + 1) u Q lam G Fl e →
    FHGR.Zwact rk M F q μ m j y g ext Q lam G Fl
      (fun fl => e.prob rk P (FHGR.Hof g) ⟨Q,lam,G,fl,false⟩) ≤
    E (C * (u ^ 2 + 1)) * FHG.Zw rk P g' 0 (FHG.Pref M F q μ u) ext Q lam
      (FHGR.lowG G) (FHGR.Hof g) Fl
      (fun fl => e.prob rk P (FHGR.Hof g) ⟨Q,lam,FHGR.lowG G,fl,false⟩) + E (-(u ^ 3)) * Zr

def Differences (Φ U : FHG.MPot) (ext : FHG.ExtM) (Q : Box) (lam : Record) (A : ℝ) :=
  Change Q lam.wlo lam.whi lam.timed (FHG.PhiOnM Φ Q ext []) (FHG.PhiOnM U Q ext []) 0 A ∧
  ∀ G, FHG.GraphOk Q G → Change Q lam.wlo lam.whi (FHG.presG Q lam G)
    (FHG.PhiOnM Φ Q ext G.marks) (FHG.PhiOnM U Q ext G.marks) (FHG.nSrc Q G) A

structure Ready (P : Params) (F : FHG.Fix3) (Q : Box) (lam : Record) (u g C R : ℝ) (y : FHG.Fld) : Prop where
  large : 2 ≤ u
  small : y.nm * (10*R + 8*Q.vol) ≤ 1
  room : Room (u^(-P.δ)) (TT P (FHGR.Hof g) u) (Real.log (1/g)) (C*(u^2+1))
    (F.X.C₂*u^(2+P.σ)) (F.X.Cadm*TT P (FHGR.Hof g) u) (netCount Q lam).natAbs (|F.X.Cadm| * u^3)
  tail : allowance P Q - R ≤ -u^3 + cost P Q lam u F.X.Cadm (Real.log (1/g)) (FHGR.Hof g)

theorem norm_bound (hc : Q.IsCube) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hN : Tm7.norm a Φ) (hz : ∀ x m, Φ ∅ x m = 0)
    (ext : FHG.ExtM) (m : FHG.Marks) (x : History) : |FHG.PhiOnM Φ Q ext m x| ≤ 3*Q.vol := by
  cases ext with
  | open_ => exact Sc7.incident hc h0 h1 hN hz .open_ m x
  | cond h m₀ => exact Sc7.incident hc h0 h1 hN hz (.cond h m₀) m x

theorem at_wall
    (loc : FHGR.U.LocAt M F q rk μ m u) (hc : Q.IsCube) (hs : Q.s = u)
    (ha : FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam) (he : FHGR.U.ExtOk ext Q lam)
    (hg : 0 < g) (g1 : g < 1) (l : FHG.cstar F.X.P₀ * u^F.ξ ≤ Real.log (1/g))
    (hμ : |μ| ≤ 2) (hν : |2*m| ≤ 6) (hy : y.nm ≤ 1/24) (hr : FHGR.RkCh rk)
    (r1 : 1 ≤ q.r₀) (r2 : 1 ≤ q.Λ)
    (h0 : 0 ≤ q.ε₀) (h1 : q.ε₀ ≤ 1)
    (z : ∀ x l, M.pref F q μ j y g ∅ x l = 0)
    (hN : Tm7.norm q.ε₀ (M.pref F q μ j y g))
    (a : Ready (FHG.prm M F q μ m) F Q lam u g C R y)
    (hz : Differences (M.pref F q μ j y g) (FHG.Pref M F q μ u) ext Q lam (C*(u^2+1))) :
    Point rk M F q μ m j y g u (C+1) Q lam ext := by
  let P := FHG.prm M F q μ m
  let L := Real.log (1/g)
  have l0 := Real.log_pos ((one_lt_div hg).mpr g1)
  have b := a.room
  obtain ⟨_,g0,g2,g3,lo,hi⟩ := reference_law loc hc hs ha he hg rfl l l0.le b.act b.frac
  have v := norm_bound hc h0 h1 loc.c11.norm loc.c11.empty ext []
  have s : far P Q u F.X.C₂ - (u^(-P.δ)*L-1)*(u^(-P.δ)*TT P (FHGR.Hof g) u/64) ≤
      cost P Q lam u F.X.Cadm L (FHGR.Hof g)-2 := by
    unfold far cost
    linarith only [b.loss]
  have x : 2 ≤ u^3 := le_trans (by norm_num : (2:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) a.large 3)
  have t : allowance P Q - R ≤ cost P Q lam u F.X.Cadm L (FHGR.Hof g)-2 :=
    a.tail.trans (by linarith)
  unfold Point
  dsimp only
  rw [g3,← fixed_mass]
  refine ⟨denominator (y:=y) hμ hν (hy.trans (by norm_num)) hz.1 g0 g2 (sub_nonneg.mpr b.act)
    v b.cost a.small b.large lo hi s t,?_⟩
  intro G Fl e test
  have d : Q.s ^ (-P.δ) ≤ 1 := hs.symm ▸ b.frac
  have f : FHG.FlagsOk P q.r₀ Q.s Q Fl := by rw [hs];exact test.fl
  have k : ∀ i, 1 ≤ (G.edge i).charge := fun i =>
    le_trans (by have : u^(-F.X.P₀.δ) ≤ 1 := b.frac; linarith) (test.ch i)
  refine (numerator (P:=P) hμ hν hg.le g1.le hy hr test.ok.toGraphOk k d r1 f
    (hz.2 G test.ok.toGraphOk) (norm_bound hc h0 h1 hN z ext G.marks) a.small lo
    a.tail (FHGR.Hof g) e).trans (add_le_add (mul_le_mul_right' (E_le ?_) _) le_rfl)
  nlinarith [sq_nonneg u]

#print axioms at_wall
end FH.Gc7
