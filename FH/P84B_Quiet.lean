/-
Theorem B.13 on the torus, deterministic part: on a history with few moves, few
edges and no short clock, the flag has the full trial price. Old flags, the
graph and the winding of its edges play no part.
-/
import FH.P84B_Read
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.HX.Sh hiding tmE
open FH.P84A FH.BP
open FH.P84R (Dom)

/-- the clock list and the exceptional times of a flag, chosen before the history -/
structure Watch (d J : ℕ) (G : FHG.Graph) (r : ℝ) (N : Set ℝ) (T : List ℝ) : Prop where
  small : N.Countable
  short : (T.length:ℝ) ≤ 1000*(2.8*r)^7

theorem quiet {X : FHG.Fixd} (hX : FHG.FixOk X) (big : 8192 ≤ (X.P₀.B:ℝ)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop, ∀ (P : Params) (H : ℝ≥0∞) (d J : ℕ) (G : FHG.Graph) (A : Fold d J G)
      (L : Names G) (F : FHG.Flag), FHG.SameP X.P₀ P → F.r = r → ∑' ph, F.law ph = 1 →
      Dom d J F.x → 8*r ≤ d → d ≤ J → Screened P H r →
      ∃ N T, Watch d J G r N T ∧ ∀ (i : PA.KT d) (n : ℕ) (t : Fin n → ℝ) (e : Fin n → FreeEvent)
        (g : ℝ) (y : FHG.Fld) (Φ : FHG.MPot),
        t ∈ simplex (FHG.tbox d J) n → (∀ z, t z ∉ N) →
        FHG.weightT P g y Φ (path d J G i (lst t e)) ≠ 0 →
        G.E + bill (gap (2.8*r)) 0 T t ≤ C*(2.8*r)^3 →
        probe A L P H F (path d J G i (lst t e)) ≤ E (-(C*(2.8*r)^3)) := by
  have hX' := (FH.T.fixOk_iff X).mp hX
  have up : Tendsto (fun r : ℝ => 2.8*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [up.eventually (often hX' big (FH.K.rkK_ok b₀) C hC),
    up.eventually (trial_ev hX' C),eventually_ge_atTop 8192]
    with r often trial lo P H d J G A L F p hr law dom hi per sc
  subst hr
  obtain ⟨τ,t0,t1,off⟩ := shift_exists F.x F.r (faces_countable (J:=J) (G:=G))
  have h : Fits d J F.x F.r τ := ⟨dom,lo,hi,per,t0,t1⟩
  let V := yard F.x F.r τ
  have side : V.s = 2.8*F.r := rfl
  have pl : P84A.Place d J V := h.place
  let W := monitor A L F
  have w : Wide A W := (view_spec (u:=8+2*F.r) A L F.x (by linarith) per).1
  have S : Seat d J V G (Cut.localG A W) (P84T.outside d J V G) := seat h w off
  have cover : A.Covers W V := w.cover (inner pl)
  have C₀ : Cut A W V := ⟨h.small,cover⟩
  have rk : 2.8 ≤ ratio P := by
    have k : (2:ℝ) ≤ P.K := by
      have := hX'.kk.2.1
      have q : P.K = X.P₀.K := p.2.2.2.2.2.2.2.2.2
      rw [q]; exact_mod_cast (show 2 ≤ X.P₀.K by change 256 ≤ X.P₀.K at this; omega)
    unfold ratio; nlinarith
  have room : V.s/ratio P ≤ F.r := by
    rw [side,div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨insert (reduceTime J V.t1) (Set.range (fun v => (G.node v).time) ∪
      {s | s ∈ ring J V (slots V)}),ring J V (slots V),⟨?_,?_⟩,?_⟩
  · exact ((Set.countable_range _).union (List.finite_toSet _).countable).insert _
  · have a := slots_size h.cube (by rw [side]; linarith)
    have b : 1 ≤ (2.8*F.r)^7 := one_le_pow₀ (by linarith)
    rw [ring_size]
    push_cast
    rw [side] at a
    linarith
  intro i n t e g y Φ ht av ne cheap
  have wt := ne
  unfold FHG.weightT at wt
  split at wt
  swap
  · exact (wt rfl).elim
  next valid =>
  have v₀ := (path_valid pl.pos (based A) i (lst t e)).mp valid
  have v : Ready d J V G (lst t e) i (endIndex d J V (base G (lst t e)) i) := ⟨v₀.1,v₀.2,rfl⟩
  have tb : (FHG.tbox d J).t0 = 0 ∧ (FHG.tbox d J).t1 = J := by
    have : 0 < J := pl.hJ
    simp [FHG.tbox,Box.t1,this]
  have rng (z) : 0 < t z ∧ t z < J := by
    have := ht.2 z
    rwa [tb.1,tb.2] at this
  have o : Srt (lst t e) := by
    refine List.pairwise_ofFn.mpr fun a b h => ht.1 h
  have at_ {y : Ev} (hy : y ∈ lst t e) : ∃ z, y.1 = t z := by
    obtain ⟨z,rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact ⟨z,rfl⟩
  have f : Generic J V G (lst t e) := by
    refine ⟨fun y hy => ?_,fun y hy => ?_,fun y hy p hp c => ?_⟩
    · obtain ⟨z,q⟩ := at_ hy
      rw [q]; exact rng z
    · obtain ⟨z,q⟩ := at_ hy
      rw [q]; exact fun c => av z (Or.inl c)
    · obtain ⟨z,q⟩ := at_ hy
      obtain ⟨v,_,k⟩ := List.mem_filterMap.mp hp
      exact av z (Or.inr (Or.inl ⟨v,((timed_spec k).1).symm.trans (c.symm.trans q)⟩))
  obtain ⟨O,I,m⟩ := mix_exists (d:=d) (J:=J) V o
  have nest (R) (q : Reads F R) := room_nest (h.inside rfl rfl q)
  change F.probR P H (FH.P84R.recordAt _ actual (Cut.localG A W)) ≤ _
  refine (flag_read (P:=P) (H:=H) S m f v F (by linarith) nest).trans_le ?_
  letI : FHGR.U.Item3 := ⟨fun _ => False,fun _ h => h.elim⟩
  have gr := (FH.T.U.graphOk_iff V _).mp (A.graph_ok W cover)
  refine trial P H (FH.T.tF F) p room _ _ ?_
  refine often P H V _ _ _ _ p h.cube side room sc (formed S m f v)
    (unadded S m f v) gr law h.deep (sound S m f v) ⟨local_simplex m,?_,?_⟩
  · refine avoids pl m fun y hy c => ?_
    obtain ⟨z,q⟩ := at_ hy
    exact av z (Or.inr (Or.inr (q ▸ c)))
  · have b := bill_cmp pl (gap_pos (show 0 < V.s by rw [side]; linarith)) m rfl ht.1
      (fun z => (rng z).1) (slots V)
    have c : (FH.nFull V (FH.T.tG (Cut.localG A W)):ℝ) ≤ G.E := by exact_mod_cast full_edges C₀
    exact (add_le_add c b).trans cheap

#print axioms quiet
end P84B
