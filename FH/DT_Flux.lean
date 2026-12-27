/-
FH.DT_Flux: **Lemma D.10.1** (l. 3275): the net flux of the cut record through every full face is the integrated current divided by the side (`d101`). Continuity equation summed against the coordinate of the box.
No axioms, no `sorry`.
-/
import FH.DT_Box
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.KQ
theorem chain_net : ∀ (l : List En) (c c' : Letter), chain l c = some c' → (l.map fun q => q.2.2.1.n - q.2.1.n).sum = c'.n - c.n
  | [], c, c', h => by simp only [chain, Option.some.injEq] at h; subst h; simp
  | q :: l, c, c', h => by
    unfold chain at h; split_ifs at h with e
    rw [List.map_cons, List.sum_cons, chain_net l _ _ h, e]; ring
theorem TV_sum {R : Finset Site} (g : Site → ℤ) : ∀ l : List Timed, (∀ a ∈ l, ∀ u ∈ a.us, u.x ∈ R) → ∑ x ∈ R, g x * ((TV l x).map fun q => q.2.2.1.n - q.2.1.n).sum = (l.map fun a => (a.us.map fun u => g u.x * (u.a'.n - u.a.n)).sum).sum
  | [], _ => by simp [TV]
  | a :: l, h => by
    have e : ∀ x, TV (a :: l) x = UV x a ++ TV l x := fun x => rfl
    simp only [e, List.map_append, List.sum_append, mul_add, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [TV_sum g l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    congr 1
    have h0 := h a List.mem_cons_self
    unfold UV
    generalize a.us = us at h0
    induction us with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.sum_cons, ← ih fun v hv => h0 v (List.mem_cons_of_mem _ hv)]
      rw [← Finset.sum_ite_eq' R u.x (fun x => g x * (u.a'.n - u.a.n)) |>.trans (if_pos (h0 u List.mem_cons_self)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = u.x
      · subst hx; rw [if_pos rfl, List.filter_cons_of_pos (by simp)]; simp only [List.map_cons, List.sum_cons]; ring
      · rw [if_neg hx, List.filter_cons_of_neg (by simpa using fun h => hx h.symm), zero_add]
theorem ord_cons {a b a' b' : Letter} (h : ordMove a b a' b' = true) : a'.n + b'.n = a.n + b.n := by
  revert h; cases a <;> cases b <;> cases a' <;> cases b' <;> decide
/-- transfer of a move -/
def Jm (o : Bool) : FreeEvent → ℤ
  | .move _ h a _ a' _ => if h = o then a.n - a'.n else 0
  | .pin .. => 0
section
variable {m : ℕ} (hm : 2 ≤ m)
include hm
/-- one move against a coordinate -/
theorem mv_coord {p : Site} {e : FreeEvent} (he : Mv m e) (y : Site × ℝ) (hy : y.1 = p) (t : ℝ) (o : Bool) :
    (((unitsT m e).map fun u => (if o then liftZ m p.1 u.x.1 else liftZ m p.2 u.x.2) * (u.a'.n - u.a.n)).sum : ℤ) = Jm o e + m * sumDn ((cutActs m y (t, e)).filter fun a => decide (a.f = if o then .x1hi else .x2hi)) ∧
    sumDn ((cutActs m y (t, e)).filter fun a => decide (a.f = if o then .x1lo else .x2lo)) = - sumDn ((cutActs m y (t, e)).filter fun a => decide (a.f = if o then .x1hi else .x2hi)) := by
  subst hy
  rw [unitsT_eq he]
  obtain ⟨x, h, a, b, a', b', rfl, h1, h2⟩ := he
  have c := ord_cons h2
  have hm0 : 0 < m := by omega
  have q1 : ∀ z : ℤ, liftZ m y.1.1 (z % m) = liftZ m y.1.1 z := fun z => uniqZ hm0 ⟨(lfZ hm0 _ _).1, (lfZ hm0 _ _).2.1⟩ ⟨(lfZ hm0 _ _).1, (lfZ hm0 _ _).2.1⟩ (by rw [(lfZ hm0 _ _).2.2, (lfZ hm0 _ _).2.2, Int.emod_emod])
  have q2 : ∀ z : ℤ, liftZ m y.1.2 (z % m) = liftZ m y.1.2 z := fun z => uniqZ hm0 ⟨(lfZ hm0 _ _).1, (lfZ hm0 _ _).2.1⟩ ⟨(lfZ hm0 _ _).1, (lfZ hm0 _ _).2.1⟩ (by rw [(lfZ hm0 _ _).2.2, (lfZ hm0 _ _).2.2, Int.emod_emod])
  have st : ∀ o z : ℤ, liftZ m o (z + 1) = liftZ m o z + 1 ∨ (liftZ m o z = o + m - 1 ∧ liftZ m o (z + 1) = o) := fun o z => by
    have a1 := lfZ hm0 o z; have a2 := lfZ hm0 o (z + 1)
    by_cases h : liftZ m o z + 1 < o + m
    · left; refine uniqZ hm0 ⟨a2.1, a2.2.1⟩ ⟨by omega, h⟩ ?_
      rw [a2.2.2, Int.add_emod, ← a1.2.2, ← Int.add_emod]
    · right; have e : liftZ m o z = o + m - 1 := by omega
      refine ⟨e, uniqZ hm0 ⟨a2.1, a2.2.1⟩ ⟨le_rfl, by omega⟩ ?_⟩
      rw [a2.2.2, Int.add_emod, ← a1.2.2, ← Int.add_emod, e, show o + (m : ℤ) - 1 + 1 = o + m by ring, Int.add_emod_right]
  simp only [FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FHG.redT, q1, q2, add_zero]
  unfold cutActs Jm sumDn Unit1.dn
  dsimp only
  have cb : b'.n = a.n + b.n - a'.n := by linarith
  cases h
  · -- vertical
    have n1 : (nbr x false).1 = x.1 := rfl
    have n2 : (nbr x false).2 = x.2 + 1 := rfl
    rw [n1, n2]
    rcases st y.1.2 x.2 with s | ⟨s1, s2⟩
    · have c1 : ((liftZ m y.1.1 x.1, liftZ m y.1.2 (x.2 + 1)) : Site) = nbr (liftZ m y.1.1 x.1, liftZ m y.1.2 x.2) false := by simp [nbr, s]
      rw [if_pos c1]
      cases o
      · simp [s]; rw [cb]; ring
      · simp; rw [cb]; ring
    · have c1 : ¬ ((liftZ m y.1.1 x.1, liftZ m y.1.2 (x.2 + 1)) : Site) = nbr (liftZ m y.1.1 x.1, liftZ m y.1.2 x.2) false := by simp [nbr, s1, s2]; omega
      rw [if_neg c1]
      cases o
      · simp [s1, s2]; constructor <;> rw [cb] <;> ring
      · simp; rw [cb]; ring
  · have n1 : (nbr x true).1 = x.1 + 1 := rfl
    have n2 : (nbr x true).2 = x.2 := rfl
    rw [n1, n2]
    rcases st y.1.1 x.1 with s | ⟨s1, s2⟩
    · have c1 : ((liftZ m y.1.1 (x.1 + 1), liftZ m y.1.2 x.2) : Site) = nbr (liftZ m y.1.1 x.1, liftZ m y.1.2 x.2) true := by simp [nbr, s]
      rw [if_pos c1]
      cases o
      · simp; rw [cb]; ring
      · simp [s]; rw [cb]; ring
    · have c1 : ¬ ((liftZ m y.1.1 (x.1 + 1), liftZ m y.1.2 x.2) : Site) = nbr (liftZ m y.1.1 x.1, liftZ m y.1.2 x.2) true := by simp [nbr, s1, s2]; omega
      rw [if_neg c1]
      cases o
      · simp; rw [cb]; ring
      · simp [s1, s2]; constructor <;> rw [cb] <;> ring
end
theorem sumDn_app (l l' : List Action) : sumDn (l ++ l') = sumDn l + sumDn l' := by unfold sumDn; rw [List.map_append, List.sum_append]
theorem sumDn_flat {β : Type} (l : List β) (f : β → List Action) (p : Action → Bool) : sumDn (((l.map f).flatten).filter p) = (l.map fun b => sumDn ((f b).filter p)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, List.filter_append, sumDn_app, ih, List.map_cons, List.sum_cons]
theorem full_reg {m : ℕ} {Q : Box} (h1 : Q.L1 = m) (h2 : Q.L2 = m) (f : Face) {u v : ℝ} : (u, v) ∈ Tile.region Q ⟨f, 0, 0, 0⟩ ↔ match f with
    | .x1lo | .x1hi => ((Q.x2 : ℝ) ≤ u ∧ u < Q.x2 + m) ∧ Q.t0 ≤ v ∧ v < Q.t0 + Q.len
    | .x2lo | .x2hi => ((Q.x1 : ℝ) ≤ u ∧ u < Q.x1 + m) ∧ Q.t0 ≤ v ∧ v < Q.t0 + Q.len
    | _ => ((Q.x1 : ℝ) ≤ u ∧ u < Q.x1 + m) ∧ (Q.x2 : ℝ) ≤ v ∧ v < Q.x2 + m := by
  cases f <;> simp [Tile.region, ivl1, ivl2, ivlt, xplane, tplane, h1, h2]
theorem liftR_mem {m : ℕ} (hm : 0 < m) (o t : ℝ) : o ≤ liftR m o t ∧ liftR m o t < o + m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold liftR
  have a := Int.floor_le ((t - o) / m); have b := Int.lt_floor_add_one ((t - o) / m)
  rw [le_div_iff₀ m0] at a; rw [div_lt_iff₀ m0] at b
  constructor <;> nlinarith
/-- **Lemma D.10.1** -/
theorem d101 : D_10_1 := by
  classical
  intro P m hm hd h he hn hr y hy f
  have hm2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [cube_sites hd hm] at he hr
  have mv : ∀ e ∈ h.2, Mv m e.2 := fun e h' => by
    obtain ⟨-, -, x, o, a, b, a', b', h1, h2, h3⟩ := he e h'; exact ⟨x, o, a, b, a', b', h1, h2, h3⟩
  set T := h.timed m with hT
  have pT : T.Perm (h.2.map fun e => ⟨e.1, unitsT m e.2, false⟩) := chron_perm _
  have iR : ∀ a ∈ T, ∀ u ∈ a.us, u.x ∈ bxS m (0, 0) := fun a ha u hu => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 (pT.mem_iff.1 ha)
    dsimp only at hu; rw [unitsT_eq (mv e h1)] at hu
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu; exact red_bx hm _
  obtain ⟨v, hv, hv'⟩ := hr
  have cl : ∀ x ∈ bxS m (0, 0), ((TV T x).map fun q => q.2.2.1.n - q.2.1.n).sum = 0 := fun x hx => by
    rw [chain_net _ _ _ ((run_iff _ _ _).1 hv x), hv' x hx, sub_self]
  -- the coordinates
  have crd : ∀ o : Bool, (h.2.map fun e => Jm o e.2).sum = -((m : ℤ) * sumDn (((h.2.map (cutActs m y)).flatten).filter fun a => decide (a.f = if o then .x1hi else .x2hi))) := fun o => by
    have a1 := TV_sum (fun x => if o then liftZ m y.1.1 x.1 else liftZ m y.1.2 x.2) T iR
    rw [Finset.sum_eq_zero fun x hx => by rw [cl x hx, mul_zero], (pT.map _).sum_eq, List.map_map] at a1
    rw [sumDn_flat]
    have a2 : (h.2.map fun e => Jm o e.2 + m * sumDn ((cutActs m y e).filter fun a => decide (a.f = if o then .x1hi else .x2hi))).sum = 0 := by
      rw [a1]; congr 1; exact List.map_congr_left fun e h' => ((mv_coord hm2 (mv e h') y rfl e.1 o).1).symm
    rw [List.sum_map_add, List.sum_map_mul_left] at a2
    linarith
  have opp : ∀ o : Bool, sumDn (((h.2.map (cutActs m y)).flatten).filter fun a => decide (a.f = if o then .x1lo else .x2lo)) = -sumDn (((h.2.map (cutActs m y)).flatten).filter fun a => decide (a.f = if o then .x1hi else .x2hi)) := fun o => by
    rw [sumDn_flat, sumDn_flat, List.map_congr_left fun e h' => (mv_coord hm2 (mv e h') y rfl e.1 o).2]
    generalize h.2 = L
    induction L with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have dsp : ∀ o : Bool, (h.2.map fun e => match e.2 with | .move _ h' a _ a' _ => if h' = o then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0).sum = (((h.2.map fun e => Jm o e.2).sum : ℤ) : ℝ) := fun o => by
    rw [show (((h.2.map fun e => Jm o e.2).sum : ℤ) : ℝ) = ((h.2.map fun e => Jm o e.2).map (Int.cast : ℤ → ℝ)).sum from by simpa using (Int.cast_list_sum (β := ℝ) (h.2.map fun e => Jm o e.2)), List.map_map]
    congr 1; refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp]; unfold Jm; cases e.2 <;> simp
  -- the actions on a full face
  have acts : ∀ a ∈ (h.2.map (cutActs m y)).flatten, ∃ e : CutEv, ∃ t, (a = e.actHi (liftR m y.2 t) ∨ a = e.actLo (liftR m y.2 t)) ∧ e.xhi ∈ bxS m y.1 ∧ e.xlo ∈ bxS m y.1 := fun a ha => by
    obtain ⟨L, hL, ha⟩ := List.mem_flatten.1 ha
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hL
    have ne : Crs m y.1 e.2 := crs_iff.1 (List.ne_nil_of_mem ha)
    rw [show e = (e.1, e.2) from rfl, cutActs_mk (mv e h1) ne (s := 0) (κ := 0)] at ha
    obtain ⟨x, o, a, b, a', b', h2, -⟩ := mv e h1
    refine ⟨mkE m y 0 0 e.2, e.1, by simpa using ha, ?_, ?_⟩ <;> rw [h2] <;> exact lf_mem hm _
  have onF : ∀ F : Face, F.temporal = false → sumDn (onTile (cutBox m hm y) (cutRec m y h) ⟨F, 0, 0, 0⟩) = sumDn (((h.2.map (cutActs m y)).flatten).filter fun a => decide (a.f = F)) := fun F hF => by
    unfold onTile cutRec; dsimp only
    congr 1; refine List.filter_congr fun a ha => decide_eq_decide.2 ⟨fun h => h.1, fun h1 => ⟨h1, ?_⟩⟩
    obtain ⟨e, t, h2, b1, b2⟩ := acts a ha
    have b1 := mem_bxS.1 b1; have b2 := mem_bxS.1 b2; have b3 := liftR_mem hm y.2 t
    have c1 : (((y.1.1 : ℝ) ≤ e.xhi.1 ∧ (e.xhi.1 : ℝ) < y.1.1 + m) ∧ (y.1.2 : ℝ) ≤ e.xhi.2 ∧ (e.xhi.2 : ℝ) < y.1.2 + m) := by exact_mod_cast b1
    have c2 : (((y.1.1 : ℝ) ≤ e.xlo.1 ∧ (e.xlo.1 : ℝ) < y.1.1 + m) ∧ (y.1.2 : ℝ) ≤ e.xlo.2 ∧ (e.xlo.2 : ℝ) < y.1.2 + m) := by exact_mod_cast b2
    subst h1
    have r := fun f u v => full_reg (m := m) (Q := cutBox m hm y) rfl rfl f (u := u) (v := v)
    rcases h2 with rfl | rfl
    · cases ho : e.hor <;> simp only [CutEv.actHi, CutEv.fhi, ho, if_true, Bool.false_eq_true, if_false, faceFoot] <;> rw [r]
      · exact ⟨c1.1, b3⟩
      · exact ⟨c1.2, b3⟩
    · cases ho : e.hor <;> simp only [CutEv.actLo, CutEv.flo, ho, if_true, Bool.false_eq_true, if_false, faceFoot] <;> rw [r]
      · exact ⟨c2.1, b3⟩
      · exact ⟨c2.2, b3⟩
  have offT : ∀ F : Face, F.temporal = true → sumDn (onTile (cutBox m hm y) (cutRec m y h) ⟨F, 0, 0, 0⟩) = 0 := fun F hF => by
    unfold onTile cutRec; dsimp only
    rw [List.filter_eq_nil_iff.2 fun a ha => ?_]; · rfl
    simp only [decide_eq_true_eq]; rintro ⟨h1, -⟩
    obtain ⟨e, t, h2, -⟩ := acts a ha
    rw [← h1] at hF
    rcases h2 with rfl | rfl <;> cases ho : e.hor <;> simp [CutEv.actHi, CutEv.actLo, CutEv.fhi, CutEv.flo, ho, Face.temporal] at hF
  -- the word at every time has the same content
  have cn : ∀ t, count (bxS m (0, 0)) (wordAt h.1 T t) = count (bxS m (0, 0)) h.1 := fun t => by
    have one : ∀ x, One T x := fun x a ha => by
      obtain ⟨e, h1, rfl⟩ := List.mem_map.1 (pT.mem_iff.1 ha)
      dsimp only; rw [unitsT_eq (mv e h1)]
      exact unit_one hm2 _ _ (fun u v h => by have := congrArg (FHG.redT m) h; dsimp only at this; rwa [red_red, red_red] at this) x
    have dst : ∀ x, Dst T x := fun x => by
      refine pT.symm.pairwise ?_ fun h u v => (h v u).symm
      rw [List.pairwise_map]
      exact (List.pairwise_map.1 hn).imp fun h _ _ => h
    have eT : chron T = T := List.mergeSort_of_sorted ((chron_le _).imp fun h => by simpa using h)
    have ws := fun x => wordAt_site one dst (fun x => by rw [eT]; exact ⟨_, (run_iff _ _ _).1 hv x⟩) t x
    rw [eT] at ws
    unfold count; rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have a1 := TV_sum (fun _ => 1) (T.filter fun a => decide (a.t ≤ t)) fun a ha => iR a (List.mem_of_mem_filter ha)
    rw [show ∑ x ∈ bxS m (0, 0), ((wordAt h.1 T t x).n - (h.1 x).n) = ∑ x ∈ bxS m (0, 0), 1 * ((TV (T.filter fun a => decide (a.t ≤ t)) x).map fun q => q.2.2.1.n - q.2.1.n).sum from Finset.sum_congr rfl fun x _ => by
      rw [one_mul, TV_filter T (fun r => decide (r ≤ t)) x]; exact (chain_net _ _ _ (ws x).symm).symm, a1]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 (pT.mem_iff.1 (List.mem_of_mem_filter ha))
    obtain ⟨x, o, a, b, a', b', h2, -, h3⟩ := mv e h1
    have := ord_cons h3
    dsimp only; rw [h2]; simp only [unitsT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
  have occ : occupation (cubeBox (m / b₀)) h.1 (h.timed m) = m * (count (bxS m (0, 0)) h.1 : ℝ) := by
    unfold occupation; rw [cube_sites hd hm, (cube_len hd hm).1, (cube_len hd hm).2, ← hT]
    simp only [cn]; rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have vol : (cubeBox (m / b₀)).vol = (m : ℝ) ^ 3 := by
    have h1 : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
    have h2 : b₀ * max (m / b₀) 1 = m := by rw [max_eq_left h1, Nat.mul_div_cancel' hd]
    have h3 : (b₀ : ℝ) * ((max (m / b₀) 1 : ℕ) : ℝ) = m := by exact_mod_cast h2
    unfold Box.vol cubeBox; dsimp only; rw [h2]; first | rw [h3]; ring | (rw [← Nat.cast_one, ← Nat.cast_max, h3]; ring) | (push_cast at h3 ⊢; rw [h3]; ring)
  have c0 : curT P m h 0 = -((m : ℝ) * (sumDn (((h.2.map (cutActs m y)).flatten).filter fun a => decide (a.f = .x1hi)) : ℝ)) := by
    refine (dsp true).trans ?_; rw [crd true]; push_cast; rfl
  have c1 : curT P m h 1 = -((m : ℝ) * (sumDn (((h.2.map (cutActs m y)).flatten).filter fun a => decide (a.f = .x2hi)) : ℝ)) := by
    refine (dsp false).trans ?_; rw [crd false]; push_cast; rfl
  have c2 : curT P m h 2 = m * (count (bxS m (0, 0)) h.1 : ℝ) - P.ν * (m : ℝ) ^ 3 := by
    show occupation _ _ _ - P.ν * _ = _; rw [occ, vol]
  have st : ∀ F : Face, F.temporal = true → Tile.sites (cutBox m hm y) ⟨F, 0, 0, 0⟩ = bxS m y.1 := fun F hF => by
    unfold Tile.sites; rw [cut_sites, Finset.filter_eq_self]
    intro x hx
    have b1 := mem_bxS.1 hx
    have c1 : (((y.1.1 : ℝ) ≤ x.1 ∧ (x.1 : ℝ) < y.1.1 + m) ∧ (y.1.2 : ℝ) ≤ x.2 ∧ (x.2 : ℝ) < y.1.2 + m) := by exact_mod_cast b1
    have r := fun f u v => full_reg (m := m) (Q := cutBox m hm y) rfl rfl f (u := u) (v := v)
    cases F <;> simp only [Face.temporal, Bool.false_eq_true] at hF <;> rw [r] <;> exact c1
  have np : count (bxS m y.1) (cutWord m y h) = count (bxS m (0, 0)) h.1 := by
    rw [← cn (liftR m 0 y.2)]; unfold count
    exact sum_red hm y.1 fun x => (wordAt h.1 T (liftR m 0 y.2) x).n
  have cd : ((bxS m y.1).card : ℝ) = (m : ℝ) ^ 2 := by rw [card_bxS]; push_cast; rfl
  cases f
  · show -((sumDn (onTile _ _ ⟨.x1lo, 0, 0, 0⟩) : ℤ) : ℝ) = -curT P m h 0 / m
    rw [onF _ rfl, c0]; have := opp true; simp only [if_true] at this; rw [this]; push_cast; field_simp
  · show -((sumDn (onTile _ _ ⟨.x1hi, 0, 0, 0⟩) : ℤ) : ℝ) = curT P m h 0 / m
    rw [onF _ rfl, c0]; field_simp
  · show -((sumDn (onTile _ _ ⟨.x2lo, 0, 0, 0⟩) : ℤ) : ℝ) = -curT P m h 1 / m
    rw [onF _ rfl, c1]; have := opp false; simp only [Bool.false_eq_true, if_false] at this; rw [this]; push_cast; field_simp
  · show -((sumDn (onTile _ _ ⟨.x2hi, 0, 0, 0⟩) : ℤ) : ℝ) = curT P m h 1 / m
    rw [onF _ rfl, c1]; field_simp
  · show -((NP _ (cutWord m y h) ⟨.tlo, 0, 0, 0⟩ : ℝ) - P.ν * _) - ((sumDn (onTile _ _ ⟨.tlo, 0, 0, 0⟩) : ℤ) : ℝ) = -curT P m h 2 / m
    unfold NP; rw [offT _ rfl, st _ rfl, np, cd, c2]; field_simp; push_cast; ring
  · show ((NP _ (cutWord m y h) ⟨.thi, 0, 0, 0⟩ : ℝ) - P.ν * _) - ((sumDn (onTile _ _ ⟨.thi, 0, 0, 0⟩) : ℤ) : ℝ) = curT P m h 2 / m
    unfold NP; rw [offT _ rfl, st _ rfl, np, cd, c2]; field_simp; push_cast; ring
end FH.DT
#print axioms FH.DT.d101
