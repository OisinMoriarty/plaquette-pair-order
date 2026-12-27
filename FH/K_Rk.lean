/-
FH.K_Rk: **one rank rule with `RankOk`, `RankLoc` and measurable ranks.** `rkK g0 Q G` is chosen as a function of the combinatorial data of B.D3 only (`dat`: crossing edges, their faces and
increments, the two trees of the time faces). Along a measurable family of boxes these data have countably many values (`Dm`). No axioms, no `sorry`.
-/
import FH.K_Dm
open MeasureTheory
noncomputable section
namespace FH.K
open FH FH.Fin Classical
variable {Z : Type} [MeasurableSpace Z]

/-- the data that a rank rule may read -/
structure RDat where
  cr : Finset ℕ
  fc : ℕ → Face
  sn : ℕ → ℤ
  lo : CapTree ℕ
  hi : CapTree ℕ
  T : Prop
def tm (d : RDat) (f : Face) : CapTree ℕ := if f = .tlo then d.lo else d.hi
def dat (g0 : ℕ) (Q : Box) (G : B.Graph) : RDat where
  cr := G.crossing Q
  fc := fun e => if e ∈ G.crossing Q then G.face Q e else .x1lo
  sn := fun e => if e ∈ G.crossing Q then G.sne Q e else 0
  lo := B.capTree G Q .tlo (lastLevel g0 Q.s) 0 (0, 0)
  hi := B.capTree G Q .thi (lastLevel g0 Q.s) 0 (0, 0)
  T := Q.OnLattice ∧ ∀ e ∈ G.crossing Q, G.sne Q e = -1 ∨ G.sne Q e = 0 ∨ G.sne Q e = 1
structure RGood (d : RDat) (r : ℕ → ℕ) : Prop where
  bij : Set.BijOn r d.cr (Set.Icc 1 d.cr.card)
  faces : ∀ e ∈ d.cr, ∀ e' ∈ d.cr, B.faceIdx (d.fc e) < B.faceIdx (d.fc e') → r e < r e'
  spat : ∀ e ∈ d.cr, ∀ e' ∈ d.cr, d.fc e = d.fc e' → (d.fc e).temporal = false → e < e' → r e < r e'
  temp : d.T → ∀ f : Face, f.temporal = true → ∃ p q, Ranked d.sn (tm d f) p q ∧ (p ++ q).Pairwise fun e e' => r e < r e'
def pick (d : RDat) : ℕ → ℕ := if h : ∃ r, RGood d r then h.choose else fun _ => 0
/-- the rule -/
def rkK (g0 : ℕ) : B.RankRule := fun Q G => pick (dat g0 Q G)

theorem dat_congr {g0 : ℕ} {Q : Box} {G G' : B.Graph} (h : BR.SameCross Q G G') : dat g0 Q G = dat g0 Q G' := by
  unfold dat
  rw [← h.cr, BR.capTree_congr h, BR.capTree_congr h]
  congr 1
  · funext e; split_ifs with he
    · exact h.face e he
    · rfl
  · funext e; split_ifs with he
    · exact h.sne e he
    · rfl
  · refine propext (and_congr_right fun _ => forall₂_congr fun e he => ?_)
    rw [h.sne e he]

/-- labels outside `{-1,0,1}` set to `0` -/
def clip (G : B.Graph) : B.Graph := { G with ne := fun e => if G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1 then G.ne e else 0 }
theorem exists_good {g0 : ℕ} (Q : Box) (G : B.Graph) : ∃ r, RGood (dat g0 Q G) r := by
  obtain ⟨rk, h⟩ := B.rank_exists g0
  -- `G'` = `G` or its clipped copy
  obtain ⟨G', hs, hl⟩ : ∃ G', BR.SameCross Q G G' ∧ ((dat g0 Q G).T → BR.LabOk G') := by
    by_cases hT : (dat g0 Q G).T
    · refine ⟨clip G, ⟨rfl, fun e he => rfl, fun e he => ?_, fun e he => rfl, fun e he => rfl, fun e he => rfl⟩, fun _ e _ => ?_⟩
      · have h1 := hT.2 e he
        change _ = B.Graph.sne (clip G) Q e
        have e1 : B.Graph.innerB (clip G) Q e = G.innerB Q e := rfl
        unfold B.Graph.sne at h1 ⊢
        rw [e1]
        have : (clip G).ne e = G.ne e := by
          show (if _ then _ else _) = _
          rw [if_pos]
          split_ifs at h1 <;> omega
        rw [this]
      · show (if _ then _ else _) = _ ∨ _
        split_ifs with h1
        · simpa [clip, h1] using h1
        · simp [clip, h1]
    · exact ⟨G, .refl Q G, fun h' => absurd h' hT⟩
  rw [dat_congr hs] at hl ⊢
  refine ⟨rk Q G', h.bij Q G', fun e he e' he' hf => ?_, fun e he e' he' hf ht hlt => ?_, fun hT f hf => ?_⟩
  · have he := (show e ∈ G'.crossing Q from he); have he' := (show e' ∈ G'.crossing Q from he')
    simp only [dat, if_pos he, if_pos he'] at hf
    exact h.faces Q G' e he e' he' hf
  · have he := (show e ∈ G'.crossing Q from he); have he' := (show e' ∈ G'.crossing Q from he')
    simp only [dat, if_pos he, if_pos he'] at hf ht
    exact h.spat Q G' e he e' he' hf ht hlt
  · obtain ⟨p, q, a, b⟩ := h.temp Q G' f hT.1 (hl hT) hf
    have e : tm (dat g0 Q G') f = B.capTree G' Q f (lastLevel g0 Q.s) 0 (0, 0) := by
      cases f <;> simp_all [Face.temporal, tm, dat]
    refine ⟨p, q, ?_, b⟩
    rw [e]
    refine BR.Ranked_congr a fun x hx => ?_
    simp only [dat, if_pos ((B.capTree_mem hT.1 f _ _ _ x).1 hx).1]
theorem pick_good (g0 : ℕ) (Q : Box) (G : B.Graph) : RGood (dat g0 Q G) (rkK g0 Q G) := by
  unfold rkK pick; rw [dif_pos (exists_good Q G)]; exact (exists_good Q G).choose_spec

/-- **`rkK` is a rank rule of B.D3** -/
theorem rkK_ok (g0 : ℕ) : B.RankOk g0 (rkK g0) := by
  refine ⟨fun Q G => (pick_good g0 Q G).bij, fun Q G e he e' he' hf => ?_, fun Q G e he e' he' hf ht hlt => ?_, fun Q G f hQ hl hf => ?_⟩
  · exact (pick_good g0 Q G).faces e he e' he' (by simpa only [dat, if_pos he, if_pos he'] using hf)
  · exact (pick_good g0 Q G).spat e he e' he' (by simpa only [dat, if_pos he, if_pos he'] using hf) (by simpa only [dat, if_pos he] using ht) hlt
  · obtain ⟨p, q, a, b⟩ := (pick_good g0 Q G).temp ⟨hQ, fun e he => by
      have := hl e (B.innerB_spec he).1
      unfold B.Graph.sne; split_ifs <;> omega⟩ f hf
    have e : tm (dat g0 Q G) f = B.capTree G Q f (lastLevel g0 Q.s) 0 (0, 0) := by
      cases f <;> simp_all [Face.temporal, tm, dat]
    rw [e] at a
    exact ⟨p, q, BR.Ranked_congr a fun x hx => by simp only [dat, if_pos ((B.capTree_mem hQ f _ _ _ x).1 hx).1], b⟩
/-- **it reads the crossing edges only** -/
theorem rkK_loc (g0 : ℕ) : BR.RankLoc (rkK g0) := fun Q G G' h => by unfold rkK; rw [dat_congr h]

/-! ## Measurable families of boxes -/
/-- integer data with countably many values on measurable sets; real data measurable -/
structure QM (Q : Z → Box) : Prop where
  i : Dm fun z => ((Q z).x1, (Q z).x2, (Q z).L1, (Q z).L2, (Q z).ph)
  t0 : Measurable fun z => (Q z).t0
  t1 : Measurable fun z => (Q z).t1
  s : Measurable fun z => (Q z).s
  len : Measurable fun z => (Q z).len
variable {Q : Z → Box}
theorem QM.sites (h : QM Q) : Dm fun z => (Q z).sites := h.i.comp fun q => Finset.Ico q.1 (q.1 + q.2.2.1) ×ˢ Finset.Ico q.2.1 (q.2.1 + q.2.2.2.1)
theorem QM.ph (h : QM Q) : Dm fun z => (Q z).ph := h.i.comp fun q => q.2.2.2.2
theorem QM.lat (h : QM Q) : Dm fun z => (Q z).OnLattice :=
  h.i.comp fun q => (b₀ : ℤ) ∣ q.1 - q.2.2.2.2.o.1 ∧ (b₀ : ℤ) ∣ q.2.1 - q.2.2.2.2.o.2 ∧ b₀ ∣ q.2.2.1 ∧ b₀ ∣ q.2.2.2.1
theorem QM.regT (h : QM Q) {f : Face} (hf : f.temporal = true) (j k1 k2 : ℕ) : Dm fun z => (⟨f, j, k1, k2⟩ : Tile).region (Q z) := by
  have := h.i.comp fun q => Set.Ico (xplane q.2.2.2.2.o.1 q.2.2.2.2.up1 q.1 (q.1 + q.2.2.1) j k1 : ℝ) (xplane q.2.2.2.2.o.1 q.2.2.2.2.up1 q.1 (q.1 + q.2.2.1) j (k1 + 1)) ×ˢ
    Set.Ico (xplane q.2.2.2.2.o.2 q.2.2.2.2.up2 q.2.1 (q.2.1 + q.2.2.2.1) j k2 : ℝ) (xplane q.2.2.2.2.o.2 q.2.2.2.2.up2 q.2.1 (q.2.1 + q.2.2.2.1) j (k2 + 1))
  cases f <;> first | exact this | simp [Face.temporal] at hf
theorem QM.lev (h : QM Q) (g0 : ℕ) : Dm fun z => lastLevel g0 (Q z).s := by
  have : Dm fun z => ⌊(Q z).s / g0⌋₊ := .of_countable ((Nat.floor_mono.measurable.comp (h.s.div_const _)))
  exact this.comp (Nat.log 2)
theorem QM.ms (h : QM Q) : Dm fun z => Ms (Q z).s := by
  have : Dm fun z => ⌈(Q z).s ^ 3⌉₊ := .of_countable ((Nat.ceil_mono.measurable.comp (h.s.pow_const _)))
  exact this.comp fun n => 2 ^ Nat.clog 2 n
theorem QM.inB (h : QM Q) (v : B.Node) : MeasurableSet {z | v.In (Q z)} := by
  unfold B.Node.In
  exact (h.sites.pre {S | v.site ∈ S}).inter ((measurableSet_lt h.t0 measurable_const).inter (measurableSet_lt measurable_const h.t1))
theorem QM.innerm (h : QM Q) (G : B.Graph) (e : ℕ) (b : Bool) : MeasurableSet {z | G.Inner (Q z) e b} := (h.inB _).inter (h.inB _).compl
theorem QM.cross (h : QM Q) (G : B.Graph) : Dm fun z => G.crossing (Q z) :=
  Dm.filter fun e _ => (h.innerm G e true).union (h.innerm G e false)
theorem QM.innB (h : QM Q) (G : B.Graph) (e : ℕ) : Dm fun z => G.innerB (Q z) e := Dm.ite (h.innerm G e true) (.const _) (.const _)
theorem QM.sne (h : QM Q) (G : B.Graph) (e : ℕ) : Dm fun z => G.sne (Q z) e := (h.innB G e).comp fun b => if b then G.ne e else -G.ne e
theorem QM.faceOut (h : QM Q) (v : B.Node) : Dm fun z => B.faceOut (Q z) v := by
  unfold B.faceOut
  refine .ite (h.i.pre {q | v.site.1 < q.1}) (.const _) (.ite (h.i.pre {q | q.1 + q.2.2.1 ≤ v.site.1}) (.const _) (.ite (h.i.pre {q | v.site.2 < q.2.1}) (.const _)
    (.ite (h.i.pre {q | q.2.1 + q.2.2.2.1 ≤ v.site.2}) (.const _) (.ite (measurableSet_le measurable_const h.t0) (.const _) (.const _)))))
theorem QM.face (h : QM Q) (G : B.Graph) (e : ℕ) : Dm fun z => G.face (Q z) e :=
  (h.innB G e).bind (G := fun b z => B.faceOut (Q z) (G.node (G.end_ e (!b)))) fun b => h.faceOut _
theorem QM.site2 (h : QM Q) (G : B.Graph) (e : ℕ) : Dm fun z => G.site2 (Q z) e :=
  (h.innB G e).comp fun b => ((((G.node (G.end_ e b)).site.1 : ℝ)), ((G.node (G.end_ e b)).site.2 : ℝ))
theorem QM.tree (h : QM Q) (G : B.Graph) {f : Face} (hf : f.temporal = true) : ∀ (m j : ℕ) (k : ℕ × ℕ), Dm fun z => B.capTree G (Q z) f m j k
  | 0, j, k => by
    simp only [B.capTree]
    refine Dm.comp (F := fun z => (G.crossing (Q z)).filter fun e => G.face (Q z) e = f ∧ G.site2 (Q z) e ∈ (⟨f, j, k.1, k.2⟩ : Tile).region (Q z)) ?_ fun S => CapTree.leaf (S.sort (· ≤ ·))
    exact (h.cross G).bind (G := fun S z => S.filter fun e => G.face (Q z) e = f ∧ G.site2 (Q z) e ∈ (⟨f, j, k.1, k.2⟩ : Tile).region (Q z)) fun S =>
      Dm.filter (S := S) (p := fun z e => G.face (Q z) e = f ∧ G.site2 (Q z) e ∈ (⟨f, j, k.1, k.2⟩ : Tile).region (Q z)) fun e _ => ((h.face G e).2 f).inter (((h.site2 G e).pair (h.regT hf j k.1 k.2)).pre {q | q.1 ∈ q.2})
  | m + 1, j, k => by
    simp only [B.capTree]
    exact Dm.comp (F := fun z i => B.capTree G (Q z) f m (j + 1) (kid k i)) (.pi fun i => h.tree G hf m (j + 1) (kid k i)) CapTree.node
theorem QM.dat (h : QM Q) (g0 : ℕ) (G : B.Graph) : Dm fun z => dat g0 (Q z) G := by
  have cr := h.cross G
  have mem : ∀ e, MeasurableSet {z | e ∈ G.crossing (Q z)} := fun e => cr.pre {S | e ∈ S}
  have nm : ∀ z, ∀ e ∉ G.E, e ∉ G.crossing (Q z) := fun z e he h => he (Finset.mem_filter.1 h).1
  have fc : Dm fun z e => if e ∈ G.crossing (Q z) then G.face (Q z) e else Face.x1lo :=
    Dm.fin G.E .x1lo (fun e _ => .ite (mem e) (h.face G e) (.const _)) fun z e he => if_neg (nm z e he)
  have sn : Dm fun z e => if e ∈ G.crossing (Q z) then G.sne (Q z) e else 0 :=
    Dm.fin G.E 0 (fun e _ => .ite (mem e) (h.sne G e) (.const _)) fun z e he => if_neg (nm z e he)
  have lo : Dm fun z => B.capTree G (Q z) .tlo (lastLevel g0 (Q z).s) 0 (0, 0) :=
    (h.lev g0).bind (G := fun m z => B.capTree G (Q z) .tlo m 0 (0, 0)) fun m => h.tree G rfl m 0 (0, 0)
  have hi : Dm fun z => B.capTree G (Q z) .thi (lastLevel g0 (Q z).s) 0 (0, 0) :=
    (h.lev g0).bind (G := fun m z => B.capTree G (Q z) .thi m 0 (0, 0)) fun m => h.tree G rfl m 0 (0, 0)
  have T : Dm fun z => (Q z).OnLattice ∧ ∀ e ∈ G.crossing (Q z), G.sne (Q z) e = -1 ∨ G.sne (Q z) e = 0 ∨ G.sne (Q z) e = 1 := by
    refine h.lat.map2 ((cr.pair sn).comp fun q => ∀ e ∈ q.1, q.2 e = -1 ∨ q.2 e = 0 ∨ q.2 e = 1) (fun a b => a ∧ b) |> fun k => ?_
    have e : (fun z => (Q z).OnLattice ∧ ∀ e ∈ G.crossing (Q z), G.sne (Q z) e = -1 ∨ G.sne (Q z) e = 0 ∨ G.sne (Q z) e = 1) = fun z => (Q z).OnLattice ∧ ∀ e ∈ G.crossing (Q z),
        (if e ∈ G.crossing (Q z) then G.sne (Q z) e else 0) = -1 ∨ (if e ∈ G.crossing (Q z) then G.sne (Q z) e else 0) = 0 ∨ (if e ∈ G.crossing (Q z) then G.sne (Q z) e else 0) = 1 := by
      funext z; refine propext (and_congr_right fun _ => forall₂_congr fun e he => ?_); rw [if_pos he]
    rw [e]; exact k
  exact ((cr.pair fc).pair ((sn.pair lo).pair (hi.pair T))).comp fun q => (⟨q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2⟩ : RDat)
/-- **measurable ranks** -/
theorem QM.rank (h : QM Q) (g0 : ℕ) (G : B.Graph) (e : ℕ) : Dm fun z => rkK g0 (Q z) G e := (h.dat g0 G).comp fun d => pick d e

#print axioms rkK_ok
#print axioms rkK_loc
#print axioms QM.rank
end FH.K
