/-
FH.R3_Ex: nontrivial examples for the structures used as hypotheses: graphs of Parts B, F, G with physical nodes and a labelled path; the fixed constants of Part G; a model with
`Good`, `Ok`, `TieS`, `PrefS` and a NONZERO prefix; `SepC` with given data on the face opposite to the raw face; `CutConv`. No axioms, no `sorry`.
-/
import FH.R3_PotOk
import FH.HX_SD
import FH.W_Rank
import FH.X_OpB
import FH.U_GStmt
open MeasureTheory
noncomputable section
namespace FH.R3
open FH Letter

/-! ## A graph with two physical nodes and a labelled path
`c → d` at `(0,0)`, time `3/2`; stations `((0,0),1)`, `((1,0),1)`; `d → c` at `(1,0)`, time `3/2`. One unit of count runs along spoke, horizontal edge, spoke. -/
def nd : Fin 4 → Node := ![.phys (0, 0) (3 / 2) .c .d 0 none, .station (0, 0) 1, .station (1, 0) 1, .phys (1, 0) (3 / 2) .d .c 0 none]
def ed : Fin 3 → GEdge 4 := ![⟨1, 0, 1, 0, ((0, 0), 1), ((0, 0), 3 / 2), true, 5⟩, ⟨2, 1, 1, 0, ((1, 0), 1), ((0, 0), 1), true, 5⟩, ⟨3, 2, 1, 0, ((1, 0), 3 / 2), ((1, 0), 1), true, 5⟩]
def gr : Graph := ⟨4, nd, 3, ed⟩
theorem fl32 : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
theorem gr_local (v : Fin 4) : LocalRule gr v := by
  unfold LocalRule
  show (∑ e : Fin 3, if (ed e).hd = v then (ed e).ne else 0) - (∑ e : Fin 3, if (ed e).tl = v then (ed e).ne else 0) = (nd v).dn - (nd v).src ∧
    (∑ e : Fin 3, ((if (ed e).hd = v then (ed e).pe else 0) + (if (ed e).tl = v then (ed e).pe else 0))) = (nd v).dpar
  simp only [Fin.sum_univ_three]
  fin_cases v <;> simp [ed, nd, Node.dn, Node.src, Node.dpar, Letter.n, Letter.par]
theorem gr_ok (Q : Box) : GraphOk Q gr where
  lab e := by change Fin 3 at e; right; right; show (ed e).ne = 1; fin_cases e <;> rfl
  kind e := by
    change Fin 3 at e; show EdgeKind (ed e).tl₀ (ed e).hd₀
    fin_cases e
    · right; right; exact ⟨rfl, Or.inl (Or.inl (by simp [ed, fl32]))⟩
    · left; exact ⟨by simp [ed, adjacent], rfl, 1, by simp [ed]⟩
    · right; right; exact ⟨rfl, Or.inr (Or.inl (by simp [ed, fl32]))⟩
  ends e := by
    change Fin 3 at e; show (nd (ed e).tl).site = (ed e).tl₀.1 ∧ (nd (ed e).hd).site = (ed e).hd₀.1 ∧ |(nd (ed e).tl).time - (ed e).tl₀.2| ≤ 1 + η / 2 ∧ |(nd (ed e).hd).time - (ed e).hd₀.2| ≤ 1 + η / 2
    fin_cases e <;> simp [ed, nd, Node.site, Node.time, η] <;> norm_num
  src v x u a a' s b h := by
    change Fin 4 at v; change nd v = _ at h
    fin_cases v <;> simp [nd] at h <;> exact Or.inl h.2.2.2.2.1.symm
  inc v _ := by
    change Fin 4 at v; show ∃ e : Fin 3, (ed e).tl = v ∨ (ed e).hd = v
    fin_cases v
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨2, Or.inl rfl⟩
  cap v x u a a' s j h := by change Fin 4 at v; change nd v = _ at h; fin_cases v <;> simp [nd] at h
  dist v v' hv h1 h2 h3 := by
    change Fin 4 at v v'; change (nd v).isPhys = true at h1; change (nd v').isPhys = true at h2; change (nd v).site = (nd v').site at h3
    fin_cases v <;> fin_cases v' <;> simp [nd, Node.isPhys, Node.site] at h1 h2 h3 hv
  rule v _ := gr_local v
theorem gr_noiso : FH.U.NoIso gr := by
  intro v; change Fin 4 at v; show ∃ e : Fin 3, (ed e).tl = v ∨ (ed e).hd = v
  fin_cases v
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨2, Or.inl rfl⟩
theorem gr_base : CapBase gr := by
  intro v x u a a' s j h; change Fin 4 at v; change nd v = _ at h; fin_cases v <;> simp [nd] at h
theorem gr_hist : FH.U.Hist gr := by
  intro e; change Fin 3 at e
  show FH.U.EndH (nd (ed e).tl) (ed e).tl₀ ∧ FH.U.EndH (nd (ed e).hd) (ed e).hd₀
  fin_cases e <;> simp [ed, nd, FH.U.EndH]
/-- **`FH.U.GraphOk`** has a member with physical nodes and nonzero labels, for every box; in a box that contains the path all edges are full, in a box that separates the two sites
the horizontal edge is loose -/
theorem graphOk_U (Q : Box) : FH.U.GraphOk Q gr := ⟨gr_ok Q, gr_noiso, gr_base, gr_hist⟩

/-! ## The constants of Part G -/
def fixG : FHG.Fixd := ⟨satP, 1 / 10, 5 / 12, 1 / 608000, 1 / 15200, 1 / 20, 1 / 4, 1, 1, 1, 1, 1, 1⟩
def fix3 : FHG.Fix3 := ⟨fixG, 1 / 8, 5 / 4, 1, 5, 2, 1⟩
theorem fixG_ok : FHG.FixOk fixG := by
  constructor <;> simp only [fixG, satP, Params.ξ₁, Params.δ, b₀] <;> norm_num
  · exact ⟨8, by norm_num⟩
  · exact ⟨20, by norm_num⟩
theorem fix3_ok : fix3.Ok where
  x := fixG_ok
  θ := by norm_num [fix3]
  g2 := by norm_num [fix3, FHG.Fix3.κs, FHG.Fix3.ξ, FHG.Fix3.γ, FHG.Fix3.σ, fixG, satP, Params.ξ₁]
  s := by
    refine ⟨by norm_num [fix3], by norm_num [fix3], ?_, by norm_num [fix3], by norm_num [fix3], by norm_num [fix3]⟩
    show (5 / 4 : ℝ) ^ (1 : ℝ) < Real.sqrt 2
    rw [Real.rpow_one]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  cp := by norm_num [fix3]
/-- the class of admitted lists can be the one with `Fix3.Ok`: then it is not empty -/
def item3 : FHGR.U.Item3 := ⟨fun F => F.Ok, fun _ h => h⟩
theorem adm3_sat : @FHGR.U.Adm3 item3 fix3 := by unfold FHGR.U.Adm3; exact fix3_ok
/-- the parameters after it exist for every threshold (`Par.exists_ok`) -/
theorem par_sat (t : FHG.Thr) : ∃ q : FHG.Par, q.Ok fix3 t := FHG.Par.exists_ok t

/-! ## A model with a nonzero prefix -/
/-- **`Good`, `Ok`, `TieS`, `PrefS` hold together, with a prefix that is not zero from stage 1 on** -/
theorem model_sat [FHGR.U.Item3] : ∃ (D : FH.HI.Local) (M : FHG.Model), D.Good ∧ M.Ok ∧ FH.HX.TieS D M 0 ∧ FHGR.U.W.PrefS M ∧
    ∀ F (q : FHG.Par) μ J, 0 < q.ε₀ → J ≠ 0 → M.pref F q μ J FHG.Fld.zero 0 ≠ fun _ _ _ => 0 := by
  obtain ⟨D, hD⟩ := FH.HX.exists_good
  let M := FH.HX.modelOf D (fun _ _ _ _ _ _ _ => 0) (fun _ q _ j _ _ => if j = 0 then fun _ _ _ => 0 else pot (q.ε₀ / 192))
  have e : withPot M = M := rfl
  refine ⟨D, M, hD, FH.HX.modelOf_Ok hD _ _, FH.HX.modelOf_TieS D _ _, e ▸ prefS_withPot M, fun F q μ J h0 hJ h => ?_⟩
  have h1 : M.pref F q μ J FHG.Fld.zero 0 = pot (q.ε₀ / 192) := if_neg hJ
  have h2 := congrFun (congrFun (congrFun (h1.symm.trans h) {((0, 0), 0)}) ⟨fun _ => .e, []⟩) []
  rw [pot_cell] at h2; linarith

/-! ## Given data on the face opposite to the raw face -/
def gvA : Action := ⟨3 / 4, ⟨(0, 0), .c, .e⟩, .x1lo, (((0 : ℤ) : ℝ), 3 / 4), .half⟩
def gvB : Action := ⟨3 / 4, ⟨(1, 0), .e, .c⟩, .x1hi, (((0 : ℤ) : ℝ), 3 / 4), .half⟩
/-- a half-action on the raw face `x₁ = 0` and one, AT THE SAME TIME, on the opposite face, which carries given data -/
def gv (w : Word) : Record := ⟨w, w, [gvA, gvB]⟩
theorem sepC_given (Pal : FH.Palette) (P : Params) (Cs : ℝ) (Q : Box) (w : Word) : FH.X.SepC Pal P Cs Q (gv w) Q (gv w) {.x1lo} := by
  have nf : ∀ a ∈ (gv w).acts, ¬ FH.X.NewF {.x1lo} a.f := by
    intro a ha h
    simp only [gv, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h.1 (by simp [gvA])
    · exact h.2 (by simp [gvB, Face.opp])
  have ad : (gv w).added = [] := by simp [Record.added, gv, gvA, gvB]
  refine ⟨⟨fun a ha h => absurd h (nf a ha), ?_⟩, fun a ha h => absurd h (nf a ha), ?_, fun i hi => ⟨i, hi, rfl⟩, ?_, by simp [ad], by simp [ad], by simp [ad], by simp [ad], by simp [ad], by simp [ad], ?_⟩
  · exact List.Pairwise.imp_of_mem (fun {a b} ha _ _ h => absurd h (nf a ha)) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
  · intro a ha _; simp only [gv, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> rfl
  · intro a ha h; simp only [gv, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> simp [gvA, gvB] at h
  · simp [FH.X.SiteGap, gv, gvA, gvB]
/-- the old condition fails for this record -/
theorem sepStd_given (P : Params) (Cs : ℝ) (Q : Box) (hQ : 0 < Q.s) (w : Word) : ¬ SepStd P Cs Q (gv w) Q (gv w) {.x1lo} := by
  intro h
  have h1 := (h.1 gvB (by simp [gv]) (by simp [gvB])).1 (3 / 4) (by simp [Record.clock, gv, gvA, gvB])
  have h2 := Real.rpow_pos_of_pos hQ (-Cs)
  simp [gvB] at h1; linarith

#print axioms graphOk_U
#print axioms fix3_ok
#print axioms model_sat
#print axioms sepC_given
#print axioms sepStd_given
end FH.R3
