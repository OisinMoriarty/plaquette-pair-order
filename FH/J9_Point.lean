/- The individual cut with the two endpoint words identified.
   The weight proof follows KQ_Cut, retaining the witness of the two words. -/
import FH.KQ_Cut
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.HX.Cu.J9
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FH.HX.Cu.KQ (InB SC recP_str)

open Classical in
def inside (B : Box) (ℓ : List Ev) : List Ev := ℓ.filter fun y => inP B y.1 y.2

open Classical in
def cross (B : Box) (ℓ : List Ev) : List Ev := ℓ.filter fun y => Kc B y.1 y.2

def first (B : Box) (lam : Record) (ℓ : List Ev) : Word :=
  rst B.sites (wordAt lam.wlo (chron (lam.timed ++ ℓ.map tmE)) B.t0)

def last (B : Box) (lam : Record) (ℓ L : List Ev) (u : Word) : Option Word :=
  run (chron ((recP B lam L u u).timed ++ (inside B ℓ).map tmE)) u

/-- Restricting the parent history commutes with reading the words at
    the retained block. The other free events are invisible to the test. -/
def Reads (B : Box) (lam : Record) (f : List Ev → ℝ≥0∞)
    (φ : List Ev → Word → Word → ℝ≥0∞) : Prop :=
  ∀ (ℓ : List Ev) (u v : Word), u = first B lam ℓ → last B lam ℓ (cross B ℓ) u = some v →
    f ℓ ≤ φ (cross B ℓ) u v

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
open Classical in
/-- **the cut of one history** -/
theorem cut_pt (D : Dv I B Q S) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hg : 0 ≤ g) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {lam : Record} (hU : InB Q lam)
    (he : FHGR.U.ExtOk e Q lam) {ℓ : List Ev} (hs : ℓ.Pairwise fun y z => y.1 < z.1) (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S) {L : List Ev}
    (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (h0 : wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ ≠ 0) :
    ∃ u v : ι → Word, (∀ i ∈ I, ∀ x, x ∉ (B i).sites → u i x = .e ∧ v i x = .e) ∧
      (∀ i ∈ I, u i = first (B i) lam ℓ ∧ last (B i) lam ℓ L (u i) = some (v i)) ∧
      (∀ i ∈ I, occupation (B i) (u i)
        (chron ((recP (B i) lam L (u i) (v i)).timed ++ (inside (B i) ℓ).map tmE)) =
        occupation (B i) lam.wlo (chron (lam.timed ++ ℓ.map tmE))) ∧
      wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ ≤ ENNReal.ofReal (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * ENNReal.ofReal (L.map (ampL P g b)).prod *
        ∏ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i) (recP (B i) lam L (u i) (v i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := by
  set l := chron (lam.timed ++ ℓ.map tmE) with hl
  have c : (∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run l lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x := by
    by_contra h; apply h0; unfold wL; dsimp only; rw [if_neg h]
  obtain ⟨hok, v0, hr, hv⟩ := c
  have so := chron_so (lam.timed ++ ℓ.map tmE)
  let u : ι → Word := fun i => rst (B i).sites (wordAt lam.wlo l (B i).t0)
  let Fi : ι → List Timed := fun i => (ℓ.filter fun y => inP (B i) y.1 y.2).map tmE
  let li : ι → Word → List Timed := fun i v => chron ((recP (B i) lam L (u i) v).timed ++ Fi i)
  have liv : ∀ i v v', li i v = li i v' := fun i v v' => rfl
  have pd : ∀ {ℓ' : List Ev}, ℓ'.Sublist ℓ → (ℓ'.map tmE).Pairwise fun a b => a.t ≠ b.t := fun h => List.pairwise_map.2 ((hs.sublist h).imp fun h => h.ne)
  let Ml := ℓ.filter fun y => ¬ Cr I B y.1 y.2
  have pF : (ℓ.map tmE).Perm (L.map tmE ++ Ml.map tmE) := by
    refine ((List.filter_append_perm (fun y : Ev => decide (Cr I B y.1 y.2)) ℓ).symm.map tmE).trans ?_
    rw [List.map_append]
    refine (hL.symm.map tmE).append ?_
    simp only [Ml, decide_not]; exact List.Perm.refl _
  have pFi : ∀ i ∈ I, Fi i = (Ml.filter fun y => inP (B i) y.1 y.2).map tmE := fun i hi => by
    simp only [Fi, Ml]; rw [List.filter_filter]
    congr 1; refine List.filter_congr fun y _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, fun h' => h' i hi h⟩, fun h => h.1⟩
  have hL' : ∀ i ∈ I, ∀ y ∈ L, ¬ inP (B i) y.1 y.2 := fun i hi y hy => (of_decide_eq_true (List.mem_filter.1 (hL.mem_iff.1 hy)).2) i hi
  have hM : ∀ i ∈ I, ∀ y ∈ Ml, inP (B i) y.1 y.2 ∨ ((B i).t0 < y.1 ∧ y.1 < (B i).t1 → ∀ u ∈ y.2.units, u.x ∉ (B i).sites) := fun i hi y hy => by
    have h := of_decide_eq_true (List.mem_filter.1 hy).2
    unfold Cr at h; push_neg at h
    obtain ⟨j, hj, h⟩ := h
    by_cases hij : i = j
    · subst hij; exact Or.inl h
    · exact Or.inr fun ht u hu hx => hij (D.dis i hi j hj u.x y.1 hx ht (h.1 u hu) h.2)
  have hA : ∀ i ∈ I, ∀ v, ∀ x ∈ (B i).sites, alx x (li i v) = (alx x l).filter fun q => decide ((B i).t0 < q.1 ∧ q.1 < (B i).t1) := fun i hi v x hx =>
    al_piece hx (hL' i hi) (hM i hi) (u i) v pF (by rw [pFi i hi]) (pd (List.Sublist.refl _)) (pd List.filter_sublist)
  have hO : ∀ i ∈ I, ∀ v, ∀ x, x ∉ (B i).sites → alx x (li i v) = [] := fun i hi v x hx => al_out (Ml := Ml) hx (u i) v (by rw [pFi i hi])
  have hu : ∀ i, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun i x hx => if_pos hx
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  have ex : ∀ i, ∃ V, i ∈ I → run (li i (u i)) (u i) = some V := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨V, hV⟩ := piece_run so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)); exact ⟨V, fun _ => hV⟩
    · exact ⟨u i, fun h => absurd h hi⟩
  choose V hV using ex
  have hVo : ∀ i ∈ I, ∀ x, x ∉ (B i).sites → V i x = .e := fun i hi x hx => by
    have := (run_ch _ _ _).1 (hV i hi) x
    rw [hO i hi (u i) x hx] at this
    have e : u i x = V i x := Option.some.inj this
    rw [← e]; exact if_neg hx
  have hW : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (li i (V i)) t x = wordAt lam.wlo l t x := fun i hi x hx t h1 h2 =>
    piece_word so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)) hx h1.le h2
  refine ⟨u, V, fun i hi x hx => ⟨if_neg hx, hVo i hi x hx⟩, fun i hi => ⟨rfl,hV i hi⟩, ?_, ?_⟩
  · intro i hi
    change occupation (B i) (u i) (li i (V i)) = occupation (B i) lam.wlo l
    rw [occ_set,occ_set]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    beta_reduce
    unfold count; congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hW i hi x hx t ht.1 ht.2]
  have hocc := occ_split D lam.wlo l hW
  have hin : ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites := fun a ha => by
    rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := hU c hc
      exact ⟨h2, h3, fun u hu => by rw [List.mem_singleton.1 hu]; exact h1⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      refine ⟨(ht y hy).1, (ht y hy).2.1, fun u hu => ?_⟩
      have := hok y hy
      cases h' : y.2 with
      | move x o a b a' b' =>
        rw [h'] at this; simp only [tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exacts [this.1, this.2.1]
      | pin x a a' =>
        rw [h'] at this; simp only [tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rw [hu]; exact this.1
  obtain ⟨x1, x2⟩ := ext_agree he so hin hr hv
  have ph := phi_cut D hΦ (e := e) (h := ⟨lam.wlo, l⟩) (h' := fun i => ⟨u i, li i (V i)⟩) (fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)) hX) x1 x2
  have a0 : ∀ y : Ev, 0 ≤ ampL P g b y := fun y => mul_nonneg (by have := P.hτ; cases y.2 <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le
  have pr0 : ∀ ℓ' : List Ev, 0 ≤ (ℓ'.map (ampL P g b)).prod := fun ℓ' => by
    induction ℓ' with
    | nil => simp
    | cons y ℓ' ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (a0 y) ih
  have wi : ∀ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (V i) (recP (B i) lam L (u i) (V i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) =
      ENNReal.ofReal (((ℓ.filter fun y => inP (B i) y.1 y.2).map (ampL P g b)).prod * Real.exp (P.τ * P.μ * occupation (B i) (u i) (li i (V i)) + b 2 * (occupation (B i) (u i) (li i (V i)) - P.ν * (B i).vol) +
        FHG.PhiOnM Φ (B i) .open_ [] ⟨u i, li i (V i)⟩)) := fun i hi => by
    unfold wL; dsimp only
    rw [if_pos ⟨fun y hy => ok_in (of_decide_eq_true (List.mem_filter.1 hy).2) (hok y (List.mem_filter.1 hy).1), V i, hV i hi, fun x _ => rfl⟩]
  rw [Finset.prod_congr rfl wi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (pr0 _) (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pr0 _))]
  unfold wL; dsimp only
  rw [if_pos ⟨hok, v0, hr, hv⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [split_prod D (ampL P g b) ℓ, (hL.map _).prod_eq, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hp := (abs_le.1 ph).2
  have E : P.τ * P.μ * occupation Q lam.wlo l + b 2 * (occupation Q lam.wlo l - P.ν * Q.vol) + FHG.PhiOnM Φ Q e [] ⟨lam.wlo, l⟩ ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) +
      ∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i (V i)) + b 2 * (occupation (B i) (u i) (li i (V i)) - P.ν * (B i).vol) + FHG.PhiOnM Φ (B i) .open_ [] ⟨u i, li i (V i)⟩) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, D.vol, ← hocc]
    linarith
  have E' := Real.exp_le_exp.2 E
  rw [Real.exp_add (2 * _)] at E'
  calc _ ≤ _ := mul_le_mul_of_nonneg_left E' (mul_nonneg (pr0 _) (Finset.prod_nonneg fun i _ => pr0 _))
    _ = _ := by rw [mul_mul_mul_comm]; congr 1; exact mul_comm _ _

end FH.HX.Cu.J9
#print axioms FH.HX.Cu.J9.cut_pt
