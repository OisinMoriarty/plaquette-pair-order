import FH.P84T_Volume
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.HX.U FH.RiskT
open FHG (Fld tbox tvol Fix3 Par Thr Model prm Rj Jd topR TorOk InI)
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {d J : ℕ} {g Λ C r₀ rm : ℝ} {y : Fld} {Φ : FHG.MPot}
  {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞} {Fl : List FHG.Flag}

def ratioCost (τ : ℝ) := upperCost τ + baseCost τ

theorem prob (P : Params) (H : ℝ≥0∞) (R : Box → Record) (e : FHG.Flag) :
    e.probR P H R ≤ 1 := by
  have b : (1 - e.padmR P H R) ≤ 1 := tsub_le_self
  unfold FHG.Flag.probR
  dsimp only
  cases e.mode <;> split_ifs <;> first | exact le_rfl | exact zero_le _ | exact pow_le_one₀ (zero_le _) b

theorem list_prob (P : Params) (H : ℝ≥0∞) (R : Box → Record) (L : List FHG.Flag) :
    (L.map fun e => e.probR P H R).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (mul_le_mul' (prob P H R e) ih).trans_eq (one_mul _)

theorem empty (h : FHGR.U.NoIso G) (z : G.E = 0) : G = .empty := by
  have n : G.N = 0 := by
    by_contra! hn
    obtain ⟨e,_⟩ := h ⟨0,Nat.pos_of_ne_zero hn⟩
    have := e.isLt; omega
  cases G with
  | mk N nodes E edges =>
    change N = 0 at n
    change E = 0 at z
    subst N E
    rw [Subsingleton.elim nodes Fin.elim0,Subsingleton.elim edges Fin.elim0]
    rfl

theorem dense (h : Range P g y Φ d J) (hg : FHG.GraphOkT d J G)
    (cost : ratioCost P.τ * tvol d J + (Fl.map fun e => e.r ^ (3/2:ℝ)).sum ≤ Λ * G.E) :
    FHG.ZT P g y Φ d J G (fun a => (Fl.map fun e => e.probR P H (a.rec' rk)).prod) ≤
      FHG.er (Real.exp ((Λ+1)*G.E - 1 * (Fl.map fun e => e.r ^ (3/2:ℝ)).sum)) *
        FHG.Zper P g y Φ d J := by
  refine (h.upper hg _ (fun a => list_prob P H (a.rec' rk) Fl)).trans (le_trans ?_ (mul_le_mul' le_rfl h.lower))
  rw [FHG.er,← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  unfold ratioCost at cost
  linarith

theorem no_flags (hf : FHG.FlagsOkT r₀ rm d J Fl) (hd : (d:ℝ) < r₀) : Fl = [] := by
  cases Fl with
  | nil => rfl
  | cons e l =>
    have m : e ∈ e::l := List.mem_cons_self
    linarith [(FHG.Anchor.room hf m).1,(hf.scale _ m).1,Nat.cast_nonneg (α:=ℝ) d]

theorem paid (h : Range P g y Φ d J) (size : (d:ℝ) < r₀)
    (cost : ratioCost P.τ * tvol d J ≤ Λ) :
    FHGR.U.C25 rk P H g y Φ r₀ rm (Λ+1) 1 d J := by
  intro G L hg hf
  obtain rfl := no_flags hf size
  by_cases z : G.E = 0
  · rw [empty hg.noiso z]
    exact FHG.C25_triv P g y Φ (Λ+1) 1 d J
  apply dense h hg.toGraphOkT
  simp only [List.map_nil,List.sum_nil,add_zero]
  have p : 0 ≤ ratioCost P.τ * tvol d J := by
    unfold ratioCost upperCost baseCost tvol; positivity
  exact cost.trans (le_mul_of_one_le_right (p.trans cost) (by exact_mod_cast Nat.pos_of_ne_zero z))

#print axioms prob
#print axioms list_prob
#print axioms empty
#print axioms dense
#print axioms no_flags
#print axioms paid
end P84T
