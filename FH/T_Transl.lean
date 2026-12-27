/-
FH.T_Transl: how the parts fit. FH.G_Base is a frozen copy of the first part of FH.F_Defs in the namespace FHG, with its OWN types `Node, GEdge, Graph,
ExtM, FlagMode, Flag, Fixd, MHist`. Hence no statement of Part G can be applied to one of Part F as it stands. Here: the translation `FHG → FH`, that it
is onto, and that kernels, caps, flags and the assertions F, P, (F5), (D6), (A1) are the same statements on both sides.
No axioms, no `sorry`.
-/
import FH.FR_Stmt2
import FH.GR_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH

/-! ## The maps -/
def tN : FHG.Node → FH.Node
  | .station x j => .station x j
  | .phys x u a a' s b => .phys x u a a' s b
def sN : FH.Node → FHG.Node
  | .station x j => .station x j
  | .phys x u a a' s b => .phys x u a a' s b
theorem tN_sN (v : FH.Node) : tN (sN v) = v := by cases v <;> rfl
def tE {N : ℕ} (e : FHG.GEdge N) : FH.GEdge N := ⟨e.tl, e.hd, e.ne, e.pe, e.tl₀, e.hd₀, e.locHd, e.charge⟩
def sE {N : ℕ} (e : FH.GEdge N) : FHG.GEdge N := ⟨e.tl, e.hd, e.ne, e.pe, e.tl₀, e.hd₀, e.locHd, e.charge⟩
def tG (G : FHG.Graph) : FH.Graph := ⟨G.N, fun v => tN (G.node v), G.E, fun e => tE (G.edge e)⟩
def sG (G : FH.Graph) : FHG.Graph := ⟨G.N, fun v => sN (G.node v), G.E, fun e => sE (G.edge e)⟩
theorem tG_sG (G : FH.Graph) : tG (sG G) = G := by
  cases G; simp only [tG, sG, tN_sN]; rfl
def tX : FHG.ExtM → FH.ExtM | .open_ => .open_ | .cond h m => .cond h m
def sX : FH.ExtM → FHG.ExtM | .open_ => .open_ | .cond h m => .cond h m
theorem tX_sX (e : FH.ExtM) : tX (sX e) = e := by cases e <;> rfl
def tM : FHG.FlagMode → FH.FlagMode | .half => .half | .trials => .trials | .both => .both
def sM : FH.FlagMode → FHG.FlagMode | .half => .half | .trials => .trials | .both => .both
def tF (F : FHG.Flag) : FH.Flag := ⟨F.x, F.r, F.rho, tM F.mode, F.rnd, F.law⟩
def sF (F : FH.Flag) : FHG.Flag := ⟨F.x, F.r, F.rho, sM F.mode, F.rnd, F.law⟩
theorem tF_sF (F : FH.Flag) : tF (sF F) = F := by
  cases F with | mk x r rho m rnd law => cases m <;> rfl
theorem tFl_sFl (l : List FH.Flag) : (l.map sF).map tF = l := by
  rw [List.map_map]; conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun F _ => tF_sF F
def tH (h : FHG.MHist) : FH.MHist := ⟨h.Q, h.lam, tG h.G, h.fl, h.caps⟩
def tXd (X : FHG.Fixd) : FH.Fixd := ⟨X.P₀, X.η₀, X.κ₁, X.κd, X.c₁, X.d, X.cgap, X.C₁, X.C₂, X.Cadm, X.C4, X.Cst, X.pst⟩
def sXd (X : FH.Fixd) : FHG.Fixd := ⟨X.P₀, X.η₀, X.κ₁, X.κd, X.c₁, X.d, X.cgap, X.C₁, X.C₂, X.Cadm, X.C4, X.Cst, X.pst⟩
theorem tXd_sXd (X : FH.Fixd) : tXd (sXd X) = X := rfl
theorem fixOk_iff (X : FHG.Fixd) : FHG.FixOk X ↔ FH.FixOk (tXd X) :=
  ⟨fun h => ⟨h.g1, h.g2, h.g3, h.g4, h.g5, h.g6, h.g7, h.g8, h.g9, h.g10, h.g11, h.g12, h.pos, h.dd, h.gap, h.kk, h.bb⟩,
   fun h => ⟨h.g1, h.g2, h.g3, h.g4, h.g5, h.g6, h.g7, h.g8, h.g9, h.g10, h.g11, h.g12, h.pos, h.dd, h.gap, h.kk, h.bb⟩⟩
/-- rank rules: Part F's rule read on Part G's graphs, and back -/
def pull (rk : FH.RankRule) : FHG.RankRule := fun Q G e => rk Q (tG G) e
def push (rk : FHG.RankRule) : FH.RankRule := fun Q G e => rk Q (sG G) e
theorem sG_tG (G : FHG.Graph) : sG (tG G) = G := by
  cases G with | mk N node E edge =>
  have : ∀ v, sN (tN v) = v := fun v => by cases v <;> rfl
  simp only [tG, sG, this]; rfl
theorem pull_push (rk : FHG.RankRule) : pull (push rk) = rk := by
  funext Q G e
  have key : ∀ (G' : FHG.Graph) (h : G' = G) (e' : Fin G'.E), HEq e' e → rk Q G' e' = rk Q G e := by
    rintro _ rfl e' h; rw [eq_of_heq h]
  exact key (sG (tG G)) (sG_tG G) e HEq.rfl

/-! ## Nodes, edges, caps -/
section
variable (v : FHG.Node) (Q : Box) (G : FHG.Graph)
@[simp] theorem tN_site : (tN v).site = v.site := by cases v <;> rfl
@[simp] theorem tN_time : (tN v).time = v.time := by cases v <;> rfl
@[simp] theorem tN_src : (tN v).src = v.src := by cases v <;> rfl
@[simp] theorem tN_dn : (tN v).dn = v.dn := by cases v <;> rfl
@[simp] theorem tN_dpar : (tN v).dpar = v.dpar := by cases v <;> rfl
@[simp] theorem tN_isPhys : (tN v).isPhys = v.isPhys := by cases v <;> rfl
@[simp] theorem tN_base : (tN v).base? = v.base? := by cases v <;> rfl
@[simp] theorem tN_timed : (tN v).timed? = v.timed? := by cases v <;> rfl
@[simp] theorem tN_In : (tN v).In Q = v.In Q := by unfold FH.Node.In FHG.Node.In; simp
theorem tN_phys {v : FHG.Node} {x u a a' s b} : tN v = .phys x u a a' s b ↔ v = .phys x u a a' s b := by cases v <;> simp [tN]
theorem full_eq (e : Fin G.E) : FH.Full Q (tG G) e = FHG.Full Q G e := by
  show ((tN _).In Q ∧ (tN _).In Q) = _; rw [tN_In, tN_In]; rfl
theorem cross_eq (e : Fin G.E) : FH.Crossing Q (tG G) e = FHG.Crossing Q G e := by
  show (¬ ((tN _).In Q ↔ (tN _).In Q)) = _; rw [tN_In, tN_In]; rfl
theorem marks_eq : (tG G).marks = G.marks := by
  unfold FH.Graph.marks FHG.Graph.marks
  show ((List.finRange G.N).filter fun v => !(tN (G.node v)).isPhys).map (fun v => ((tN (G.node v)).site, (tN (G.node v)).time)) ++
    (List.finRange G.E).flatMap (fun e => [((tN (G.node (G.edge e).tl)).site, (tN (G.node (G.edge e).tl)).time),
       ((tN (G.node (G.edge e).hd)).site, (tN (G.node (G.edge e).hd)).time)]) = _
  simp only [tN_site, tN_time, tN_isPhys]
open Classical in
theorem presG_eq (lam : Record) : FH.presG Q lam (tG G) = FHG.presG Q lam G := by
  unfold FH.presG FHG.presG
  congr 1
  show ((List.finRange G.N).filter fun v => decide ((tN (G.node v)).In Q)).filterMap (fun v => (tN (G.node v)).timed?) = _
  simp only [tN_timed, tN_In]
open Classical in
theorem nSrc_eq : FH.nSrc Q (tG G) = FHG.nSrc Q G := by
  unfold FH.nSrc FHG.nSrc
  show (Finset.univ.filter fun v : Fin G.N => (tN (G.node v)).In Q ∧ (tN (G.node v)).src ≠ 0).card = _
  simp only [tN_src, tN_In]
theorem edgeX_eq (D : ℝ) (f : V3 → Fin 3 → ℝ) : FH.edgeX Q D (tG G) f = FHG.edgeX Q D G f := by
  unfold FH.edgeX FHG.edgeX
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := full_eq Q G e
  by_cases hc : FHG.Full Q G e
  · rw [if_pos (h1.symm ▸ hc : FH.Full Q (tG G) e), if_pos hc]
    show ((G.edge e).ne : ℝ) * ((((tN _).site.1 - (tN _).site.1 : ℤ) : ℝ) * _ + (((tN _).site.2 - (tN _).site.2 : ℤ) : ℝ) * _ + ((tN _).time - (tN _).time) * _) = _
    simp only [tN_site, tN_time]; rfl
  · rw [if_neg (fun h => hc (h1 ▸ h)), if_neg hc]
theorem baseOf_eq : FH.baseOf Q (tN v) = FHG.baseOf Q v := by unfold FH.baseOf FHG.baseOf; rw [tN_base, tN_time]; cases v.base? <;> rfl
theorem faceOut_eq : FH.faceOut Q (tN v) = FHG.faceOut Q v := by unfold FH.faceOut FHG.faceOut; rw [tN_site, tN_time]
theorem tG_node (v : Fin G.N) : (tG G).node v = tN (G.node v) := rfl
theorem capOf_eq (rk : FH.RankRule) (e : Fin G.E) : FH.capOf rk Q (tG G) e = FHG.capOf (pull rk) Q G e := by
  unfold FH.capOf FHG.capOf
  have h : (((tG G).node ((tG G).edge e).hd).In Q) = ((G.node (G.edge e).hd).In Q) := tN_In _ _
  by_cases hc : (G.node (G.edge e).hd).In Q
  · simp only [if_pos hc, if_pos (h.symm ▸ hc : ((tG G).node ((tG G).edge e).hd).In Q)]
    simp only [tG_node, baseOf_eq, faceOut_eq, tN_site]; rfl
  · simp only [if_neg hc, if_neg (fun x => hc (h ▸ x) : ¬ ((tG G).node ((tG G).edge e).hd).In Q)]
    simp only [tG_node, baseOf_eq, faceOut_eq, tN_site]; rfl
open Classical in
theorem capsOf_eq (rk : FH.RankRule) : FH.capsOf rk Q (tG G) = FHG.capsOf (pull rk) Q G := by
  unfold FH.capsOf FHG.capsOf
  show ((List.finRange G.E).filter fun e => decide (FH.Crossing Q (tG G) e)).map (FH.capOf rk Q (tG G)) = _
  simp only [cross_eq]
  exact List.map_congr_left fun e _ => capOf_eq Q G rk e
theorem capBase_iff : FHGR.CapBase G ↔ FH.CapBase (tG G) :=
  ⟨fun h v x u a a' s j hv => h v x u a a' s j (tN_phys.1 hv), fun h v x u a a' s j hv => h v x u a a' s j (tN_phys.2 hv)⟩
theorem localRule_iff (v : Fin G.N) : FH.LocalRule (tG G) v ↔ FHG.LocalRule G v := by
  unfold FH.LocalRule FHG.LocalRule
  show (_ = (tN _).dn - (tN _).src ∧ _ = (tN _).dpar) ↔ _
  rw [tN_dn, tN_src, tN_dpar]; rfl
theorem graphOk_iff : FHG.GraphOk Q G ↔ FH.GraphOk Q (tG G) := by
  constructor
  · intro h
    refine ⟨h.lab, h.kind, fun e => ?_, fun v x u a a' s b hv => h.src v x u a a' s b (tN_phys.1 hv), fun v hv => h.inc v ?_,
      fun v x u a a' s j hv => h.cap v x u a a' s j (tN_phys.1 hv), fun v v' hn a b c => ?_, fun v hv => (localRule_iff G v).2 (h.rule v ?_)⟩
    · have := h.ends e; show (tN _).site = _ ∧ (tN _).site = _ ∧ |(tN _).time - _| ≤ _ ∧ |(tN _).time - _| ≤ _
      simpa only [tN_site, tN_time] using this
    · have : (tN (G.node v)).isPhys = true := hv
      rwa [tN_isPhys] at this
    · have a' : (tN (G.node v)).isPhys = true := a
      have b' : (tN (G.node v')).isPhys = true := b
      have c' : (tN (G.node v)).site = (tN (G.node v')).site := c
      rw [tN_isPhys] at a' b'; rw [tN_site, tN_site] at c'
      have := h.dist v v' hn a' b' c'
      show (tN _).time ≠ (tN _).time; rwa [tN_time, tN_time]
    · have : (tN (G.node v)).In Q := hv
      rwa [tN_In] at this
  · intro h
    refine ⟨h.lab, h.kind, fun e => ?_, fun v x u a a' s b hv => h.src v x u a a' s b (tN_phys.2 hv), fun v hv => h.inc v ?_,
      fun v x u a a' s j hv => h.cap v x u a a' s j (tN_phys.2 hv), fun v v' hn a b c => ?_, fun v hv => (localRule_iff G v).1 (h.rule v ?_)⟩
    · have : (tN _).site = _ ∧ (tN _).site = _ ∧ |(tN _).time - _| ≤ _ ∧ |(tN _).time - _| ≤ _ := h.ends e
      simpa only [tN_site, tN_time] using this
    · show (tN _).isPhys = true; rwa [tN_isPhys]
    · have := h.dist v v' hn (show (tN _).isPhys = true by rwa [tN_isPhys]) (show (tN _).isPhys = true by rwa [tN_isPhys])
        (show (tN _).site = (tN _).site by rwa [tN_site, tN_site])
      have t : (tN (G.node v)).time ≠ (tN (G.node v')).time := this
      rwa [tN_time, tN_time] at t
    · show (tN _).In Q; rwa [tN_In]
end

/-! ## Histories, flags, kernels -/
theorem fits_iff (Q : Box) (lam : Record) (e : FHG.ExtM) : e.fits Q lam ↔ (tX e).fits Q lam := by cases e <;> rfl
theorem phi_eq (Φ : MPot) (Q : Box) (e : FHG.ExtM) (m : Marks) : FH.PhiOnM Φ Q (tX e) m = FHG.PhiOnM Φ Q e m := by cases e <;> rfl
theorem pres_eq (h : FHG.MHist) : (tH h).pres = h.pres := by
  unfold FH.MHist.pres FHG.MHist.pres
  show (if h.caps then h.lam.timed else FH.presG h.Q h.lam (tG h.G)) = _
  rw [presG_eq]
theorem candRec_eq (rk : FH.RankRule) (h : FHG.MHist) (Q' : Box) : FH.candRec rk (tH h) Q' = FHG.candRec (pull rk) h Q' := by
  have w : ∀ t, (tH h).word t = h.word t := fun t => by
    unfold FH.MHist.word FHG.MHist.word; rw [pres_eq]; rfl
  unfold FH.candRec FHG.candRec
  rw [w, w]
  show (⟨_, _, FH.halves Q' h.fl ++ FH.capsOf rk Q' (tG h.G)⟩ : Record) = _
  rw [capsOf_eq]; rfl
theorem prob_eq (rk : FH.RankRule) (P : Params) (H : ℝ≥0∞) (F : FHG.Flag) (h : FHG.MHist) :
    (tF F).prob rk P H (tH h) = F.prob (pull rk) P H h := by
  have e : (tF F).padm rk P H (tH h) = F.padmR P H (FHG.candRec (pull rk) h) := by
    exact congrArg (fun r : Box → Record => (tF F).avg fun Q' => @ite _ (Admitted P H Q' (r Q')) (Classical.propDecidable _) 1 0)
      (funext fun Q' => candRec_eq rk h Q')
  unfold FH.Flag.prob FHG.Flag.prob FHG.Flag.probR
  rw [e]
  cases F with | mk x r rho m rnd law => cases m <;> rfl
theorem zG_eq (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : FHG.ExtM) (Q : Box) (lam : Record) (G : FHG.Graph) (f : FreeList → ℝ≥0∞) :
    FH.ZG P g b Φ (tX ext) Q lam (tG G) f = FHG.ZG P g b Φ ext Q lam G f := by
  unfold FH.ZG FHG.ZG
  rw [nSrc_eq, edgeX_eq, marks_eq, presG_eq, phi_eq]; rfl
theorem zoF_eq (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : FHG.ExtM) (Q : Box) (lam : Record) (f : FreeList → ℝ≥0∞) :
    FH.ZoF P g b Φ (tX ext) Q lam f = FHG.ZoF P g b Φ ext Q lam f := by
  unfold FH.ZoF FHG.ZoF; rw [phi_eq]; rfl
theorem zw_eq (rk : FH.RankRule) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : FHG.ExtM) (Q : Box) (lam : Record) (G : FHG.Graph) (H : ℝ≥0∞)
    (Fl : List FHG.Flag) (f : FreeList → ℝ≥0∞) :
    FH.Zw rk P g b Φ (tX ext) Q lam (tG G) H (Fl.map tF) f = FHG.Zw (pull rk) P g b Φ ext Q lam G H Fl f := by
  unfold FH.Zw FHG.Zw
  have e1 : (∑ e : Fin G.E, @ite _ (FH.Full Q (tG G) e) (Classical.propDecidable _) ((tG G).edge e).charge 0) =
      ∑ e : Fin G.E, @ite _ (FHG.Full Q G e) (Classical.propDecidable _) (G.edge e).charge 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 := full_eq Q G e
    by_cases hc : FHG.Full Q G e
    · rw [if_pos (h1.symm ▸ hc : FH.Full Q (tG G) e), if_pos hc]; rfl
    · rw [if_neg (fun h => hc (h1 ▸ h)), if_neg hc]
  have e2 : (fun fl : FreeList => ((Fl.map tF).map fun F => F.prob rk P H ⟨Q, lam, tG G, fl, false⟩).prod * f fl) =
      fun fl => (Fl.map fun F => F.prob (pull rk) P H ⟨Q, lam, G, fl, false⟩).prod * f fl := by
    funext fl
    rw [List.map_map]
    congr 2
    exact List.map_congr_left fun F _ => prob_eq rk P H F ⟨Q, lam, G, fl, false⟩
  rw [e2, zG_eq, List.map_map]
  congr 1
  exact congrArg (fun x => er (Real.exp (-x + _))) e1
theorem flagsOk_iff (P : Params) (r₀ s : ℝ) (Q : Box) (Fl : List FHG.Flag) : FHG.FlagsOk P r₀ s Q Fl ↔ FH.FlagsOk P r₀ s Q (Fl.map tF) := by
  constructor
  · intro h
    refine ⟨?_, ?_, List.pairwise_map.2 h.disj, ?_, ?_⟩ <;> intro F hF <;> obtain ⟨F', h', rfl⟩ := List.mem_map.1 hF
    exacts [h.scale F' h', h.inside F' h', h.coef F' h', h.law F' h']
  · intro h
    have m : ∀ {F}, F ∈ Fl → tF F ∈ Fl.map tF := fun hF => List.mem_map.2 ⟨_, hF, rfl⟩
    exact ⟨fun F hF => h.scale _ (m hF), fun F hF => h.inside _ (m hF), (List.pairwise_map (R := fun F F' : FH.Flag => Disjoint (FH.Q3 F.x (16 * F.r)) (FH.Q3 F'.x (16 * F'.r)))).1 h.disj, fun F hF => h.coef _ (m hF), fun F hF => h.law _ (m hF)⟩

/-! ## The assertions -/
variable {rk : FH.RankRule} {X : FHG.Fixd} {P : Params} {Λ r₀ s : ℝ} {Φ : MPot}
/-- (F3) of GR_Stmt = (F3) of FR_Stmt -/
theorem assertF_iff : FHGR.AssertFv (pull rk) X P Λ r₀ Φ s ↔ FH.AssertFv rk (tXd X) P Λ r₀ Φ s := by
  constructor
  · intro h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    obtain ⟨G, rfl⟩ : ∃ x, tG x = G := ⟨_, tG_sG G⟩
    obtain ⟨Fl, rfl⟩ : ∃ x : List FHG.Flag, x.map tF = Fl := ⟨_, tFl_sFl Fl⟩
    obtain ⟨e, rfl⟩ : ∃ x, tF x = e := ⟨_, tF_sF e⟩
    have := h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 (by rwa [capsOf_eq] at a7) ((fits_iff _ _ _).2 a8) ((graphOk_iff _ _).2 a9) ((capBase_iff _).2 a10)
      a11 ((flagsOk_iff _ _ _ _ _).2 a12) a13 a14 a15 a16 a17
    rw [zw_eq]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; funext fl; exact prob_eq rk P H e ⟨Q, lam, G, fl, false⟩
    · unfold FH.Zo; rw [zoF_eq]
  · intro h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have := h Q H Ha b lam (tX ext) (tG G) (Fl.map tF) (tF e) a1 a2 a3 a4 a5 a6 (by rwa [capsOf_eq]) ((fits_iff _ _ _).1 a8) ((graphOk_iff _ _).1 a9)
      ((capBase_iff _).1 a10) a11 ((flagsOk_iff _ _ _ _ _).1 a12) a13 a14 a15 a16 a17
    rw [zw_eq] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; funext fl; exact (prob_eq rk P H e ⟨Q, lam, G, fl, false⟩).symm
    · unfold FH.Zo; rw [zoF_eq]
/-- (F4) -/
theorem assertP_iff : FHG.AssertP (pull rk) X P Λ r₀ Φ s ↔ FH.AssertP rk (tXd X) P Λ r₀ Φ s := by
  constructor
  · intro h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    obtain ⟨G, rfl⟩ : ∃ x, tG x = G := ⟨_, tG_sG G⟩
    obtain ⟨Fl, rfl⟩ : ∃ x : List FHG.Flag, x.map tF = Fl := ⟨_, tFl_sFl Fl⟩
    rw [zw_eq]
    exact h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 ((fits_iff _ _ _).2 a7) ((graphOk_iff _ _).2 a8) a9 ((flagsOk_iff _ _ _ _ _).2 a10)
  · intro h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have := h Q H Ha b lam (tX ext) (tG G) (Fl.map tF) a1 a2 a3 a4 a5 a6 ((fits_iff _ _ _).1 a7) ((graphOk_iff _ _).1 a8) a9 ((flagsOk_iff _ _ _ _ _).1 a10)
    rwa [zw_eq] at this
/-- (F5) -/
theorem lowerAt_iff {C : ℝ} : FHG.LowerAt P Φ C s ↔ FH.LowerAt P Φ C s := by
  constructor
  · intro h Q H Ha lam ext a1 a2 a3 a4 a5 a6
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    have := h Q H Ha lam ext a1 a2 a3 a4 a5 ((fits_iff _ _ _).2 a6)
    unfold FH.Zo; rw [zoF_eq]; exact this
  · intro h Q H Ha lam ext a1 a2 a3 a4 a5 a6
    have := h Q H Ha lam (tX ext) a1 a2 a3 a4 a5 ((fits_iff _ _ _).1 a6)
    unfold FH.Zo at this; rw [zoF_eq] at this; exact this
/-- (D6) -/
theorem termAt_iff {C : ℝ} : FHG.TermAt P Φ C s ↔ FH.TermAt P Φ C s := by
  constructor
  · intro h Q H Ha b lam ext a1 a2 a3 a4 a5 a6 a7
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    have := h Q H Ha b lam ext a1 a2 a3 a4 a5 a6 ((fits_iff _ _ _).2 a7)
    unfold FH.Zo; rw [zoF_eq]; exact this
  · intro h Q H Ha b lam ext a1 a2 a3 a4 a5 a6 a7
    have := h Q H Ha b lam (tX ext) a1 a2 a3 a4 a5 a6 ((fits_iff _ _ _).1 a7)
    unfold FH.Zo at this; rw [zoF_eq] at this; exact this
/-- (A1), periods, symmetries -/
theorem potOk_iff {e0 : ℝ} : FHG.PotOkM e0 Φ ↔ FH.PotOkM e0 Φ :=
  ⟨fun h => ⟨h.reads, h.norm, h.small, h.periods, h.rev, h.refl, h.nopin, h.meas⟩, fun h => ⟨h.reads, h.norm, h.small, h.periods, h.rev, h.refl, h.nopin, h.meas⟩⟩
end FH.T
#print axioms FH.T.assertF_iff
#print axioms FH.T.assertP_iff
#print axioms FH.T.lowerAt_iff
#print axioms FH.T.termAt_iff
#print axioms FH.T.potOk_iff
#print axioms FH.T.pull_push
