/-
FH.Gc7_Band. Separating the two changes of the potential, counting each pin exactly once.
-/
import FH.Gc7_Ready
import FH.Gc7_Pins
import FH.RS16_Rate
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

/-- Field change at fixed rate, before the separate C.13 change of rate. -/
def Field (rk : FHG.RankRule) (M : FHG.Model) : Prop :=
  ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ →
  ∀ s₀ C₁₇ Cl CK : ℝ, (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK →
    ∃ t : FHG.Thr, ∀ Cy > 0, ∃ d₀ : ℕ, ∀ q : FHG.Par, q.Ok F t →
    ∀ μ m d g y j u, d₀ ≤ d → Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g y j u →
    3/2*q.Df ≤ u → FHG.cstar F.X.P₀ * u ^ F.ξ ≤ Real.log (1/g) →
    ∀ Q : Box, Q.IsCube → Q.s = u → ∀ ext mk x,
    |FHG.PhiOnM (M.pref F q μ j y g) Q ext mk x -
      FHG.PhiOnM (M.pref F q μ j FHG.Fld.zero g) Q ext mk x| ≤ u^2+1

def Band (rk : FHG.RankRule) (M : FHG.Model) (C : ℝ) : Prop :=
  ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ →
  ∀ s₀ C₁₇ Cl CK : ℝ, (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK →
    ∃ t : FHG.Thr, ∀ Cy > 0, ∃ d₀ : ℕ, ∀ q : FHG.Par, q.Ok F t →
    ∀ μ m d g y j u, d₀ ≤ d → Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g y j u →
    3/2*q.Df ≤ u → FHG.cstar F.X.P₀ * u ^ F.ξ ≤ Real.log (1/g) →
    FHGR.U.LocAt M F q rk μ m u → ∀ (Q : Box) (lam : Record) (ext : FHG.ExtM),
    Q.IsCube → Q.s = u → FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam → FHGR.U.ExtOk ext Q lam →
    Differences (M.pref F q μ j y g) (FHG.Pref M F q μ u) ext Q lam (C*(u^2+1))

theorem band (ar : RS16.Rate7 rk M) (af : Field rk M) : ∃ C > 0, Band rk M C := by
  obtain ⟨C,v,r⟩ := ar
  refine ⟨C+1,by positivity,?_⟩
  intro F hf ht s₀ C₁₇ Cl CK h
  obtain ⟨t,k⟩ := r F hf ht s₀ C₁₇ Cl CK h
  obtain ⟨t',k'⟩ := af F hf ht s₀ C₁₇ Cl CK h
  refine ⟨t.sup t',?_⟩
  intro Cy c
  obtain ⟨dw,hw⟩ := k Cy c
  obtain ⟨df,hf'⟩ := k' Cy c
  refine ⟨max dw df,?_⟩
  intro q hq μ m d g y j u hd a hu l loc Q lam ext sq side ad he
  have m1 := hw q hq.left μ m d g y j u (max_le_iff.mp hd).1 a hu l loc Q lam ext sq side ad he
  have m2 := hf' q hq.right μ m d g y j u (max_le_iff.mp hd).2 a hu l Q sq side ext
  have work : ∀ mk pres, ((mk = [] ∧ pres = lam.timed) ∨
      ∃ G : FHG.Graph, FHG.GraphOk Q G ∧ mk = G.marks ∧ pres = FHG.presG Q lam G) →
      Change Q lam.wlo lam.whi pres (FHG.PhiOnM (M.pref F q μ j y g) Q ext mk)
        (FHG.PhiOnM (FHG.Pref M F q μ u) Q ext mk) (pres.filter Timed.pin).length
          ((C+1)*(u^2+1)) := by
    intro mk pres hpr n ts ev hts p p' h'
    have b := m1 mk pres n ts ev hpr hts p p' h'
    dsimp only at b ⊢
    rw [Nat.cast_add] at b
    let H : History := ⟨lam.wlo,allActs pres ts ev⟩
    refine (abs_sub_le _ (FHG.PhiOnM (M.pref F q μ j FHG.Fld.zero g) Q ext mk H) _).trans
      ((add_le_add (m2 mk H) b).trans ?_)
    change _ + ((pins ev + _) + _) ≤ _
    linarith
  constructor
  · have p := @work [] lam.timed (Or.inl ⟨rfl,rfl⟩)
    rw [wall_pins,Nat.cast_zero] at p
    exact @p
  intro G hG
  have v := @work G.marks (FHG.presG Q lam G) (Or.inr ⟨G,hG,rfl,rfl⟩)
  rw [prescribed] at v
  exact @v

#print axioms band
end FH.Gc7
