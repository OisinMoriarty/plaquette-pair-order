/-
Source powers and hopping displacements of the full graph divide exactly
between the retained graph and the edges and nodes inside the cut.
-/
import FH.P84T_Kernel
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor (Copy)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G} {fee : ℝ}

def srcs (G : FHG.Graph) := (Finset.univ.filter fun v => (G.node v).src ≠ 0).card

theorem image_src (c : Copy) (n : FHG.Node) : (image d J c n).src = n.src := by
  cases n <;> rfl

theorem src_cut (C : Cut A W Q) :
    srcs G = srcs C.after.graph + FHG.nSrc Q (Cut.localG A W) := by
  let S := Finset.univ.filter fun v : Fin G.N => (G.node v).src ≠ 0
  have a : (S.filter fun v => ¬ hit d J Q (G.node v)).card = srcs C.after.graph := by
    symm
    unfold srcs
    have ex (w : Fin C.after.graph.N) (h : (C.after.graph.node w).src ≠ 0) :
        ∃ v : Cut.Out d J Q G, C.after.point w = .inl v := by
      change (Cut.vertex A W Q (C.after.point w)).src ≠ 0 at h
      cases e : C.after.point w with
      | inl v => exact ⟨v,rfl⟩
      | inr v =>
        rw [e] at h
        exact absurd (image_src (-home d J (cap A W Q v.val)) (cap A W Q v.val)) h
    refine Finset.card_bij (fun w hw => (ex w (Finset.mem_filter.mp hw).2).choose.val) ?_ ?_ ?_
    · intro w hw
      have t := (ex w (Finset.mem_filter.mp hw).2).choose_spec
      have h := (Finset.mem_filter.mp hw).2
      change (Cut.vertex A W Q (C.after.point w)).src ≠ 0 at h
      rw [t] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
        (ex w (Finset.mem_filter.mp hw).2).choose.property⟩
    · intro w hw u hu e
      have t := (ex w (Finset.mem_filter.mp hw).2).choose_spec
      have s := (ex u (Finset.mem_filter.mp hu).2).choose_spec
      exact C.after.injective (t.trans ((congrArg Sum.inl (Subtype.ext e)).trans s.symm))
    · intro v hv
      obtain ⟨h,k⟩ := Finset.mem_filter.mp hv
      obtain ⟨w,hw⟩ := C.vertices.2 (.inl ⟨v,k⟩)
      have m : w ∈ Finset.univ.filter fun v => (C.after.graph.node v).src ≠ 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        change (Cut.vertex A W Q (C.after.point w)).src ≠ 0
        rw [hw]
        exact (Finset.mem_filter.mp h).2
      have t := (ex w (Finset.mem_filter.mp m).2).choose_spec
      exact ⟨w,m,congrArg Subtype.val (Sum.inl.inj (t.symm.trans hw))⟩
  have b : (S.filter fun v => hit d J Q (G.node v)).card = FHG.nSrc Q (Cut.localG A W) := by
    symm
    unfold FHG.nSrc
    refine Finset.card_bij (fun i _ => Cut.proj A W i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨u,v⟩ := (Finset.mem_filter.mp hi).2
      rw [local_node,image_src] at v
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩,⟨_,u⟩⟩
    · intro i hi k hk e
      exact C.inner_inj i ((Cut.inner_mem i).mpr (Finset.mem_filter.mp hi).2.1) k
        ((Cut.inner_mem k).mpr (Finset.mem_filter.mp hk).2.1) e
    · intro v hv
      obtain ⟨h,k⟩ := Finset.mem_filter.mp hv
      obtain ⟨i,hi,e⟩ := List.mem_map.mp ((C.inner_iff v).mpr k)
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Cut.inner_mem i).mp hi,?_⟩,e⟩
      rw [local_node,image_src,e]
      exact (Finset.mem_filter.mp h).2
  have c := Finset.filter_card_add_filter_neg_card_eq_card (s:=S)
    (fun v => hit d J Q (G.node v))
  rw [a,b] at c
  change S.card = _
  omega

/-- tilt carried by one edge -/
def pull (G : FHG.Graph) (b : Fin 3 → ℝ) (e : Fin G.E) : ℝ := let E := G.edge e
  (E.ne : ℝ) * (((E.hd₀.1.1 - E.tl₀.1.1 : ℤ) : ℝ) * b 0 +
    ((E.hd₀.1.2 - E.tl₀.1.2 : ℤ) : ℝ) * b 1 + (E.hd₀.2 - E.tl₀.2) * b 2)

theorem local_pull (A : Fold d J G) (W : Window G) (b : Fin 3 → ℝ) (i : Fin W.size) :
    pull (Cut.localG A W) b i = pull G b (W.src i).2 := by
  change ((G.edge (W.src i).2).ne:ℝ) * _ = ((G.edge (W.src i).2).ne:ℝ) * _
  congr 1
  change (((liftPt d J (W.src i).1 (G.edge (W.src i).2).hd₀).1.1 -
      (liftPt d J (W.src i).1 (G.edge (W.src i).2).tl₀).1.1 : ℤ):ℝ) * b 0 +
    (((liftPt d J (W.src i).1 (G.edge (W.src i).2).hd₀).1.2 -
      (liftPt d J (W.src i).1 (G.edge (W.src i).2).tl₀).1.2 : ℤ):ℝ) * b 1 +
    ((liftPt d J (W.src i).1 (G.edge (W.src i).2).hd₀).2 -
      (liftPt d J (W.src i).1 (G.edge (W.src i).2).tl₀).2) * b 2 = _
  simp only [liftPt,Prod.fst_add,Prod.snd_add]
  push_cast
  ring

theorem full_sum (C : Cut A W Q) (f : Fin G.E → ℝ) :
    (∑ i : Fin W.size, if FHG.Full Q (Cut.localG A W) i then f (W.src i).2 else 0) =
      ∑ e, if Both d J Q G e then f e else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (W.src i).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have v : FHG.Full Q (Cut.localG A W) i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(C.full_iff ⟨false,v.1⟩).mpr v⟩
  · intro i hi k hk e
    exact C.inject ⟨false,(Finset.mem_filter.mp hi).2.1⟩ ⟨false,(Finset.mem_filter.mp hk).2.1⟩ e
  · intro e he
    have v := (Finset.mem_filter.mp he).2
    obtain ⟨i,r,z⟩ := C.locate v.1
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(C.full_iff z).mp (r.symm ▸ v)⟩,r⟩

theorem left_sum (f : Fin G.E → ℝ) :
    (∑ i : Cut.Count d J Q G, f (Cut.old d J Q G i)) + (∑ e, if Both d J Q G e then f e else 0) =
      ∑ e, f e := by
  have a : (∑ i : Cut.Count d J Q G, f (Cut.old d J Q G i)) =
      ∑ e, if ¬ Both d J Q G e then f e else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => Cut.old d J Q G i)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Cut.not_both i⟩)
      (fun _ _ _ _ t => Cut.inj t) ?_ (fun _ _ => rfl)
    intro e he
    obtain ⟨i,h⟩ := (Cut.kept_iff e).mpr (Finset.mem_filter.mp he).2
    exact ⟨i,Finset.mem_univ _,h⟩
  rw [a,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : Both d J Q G e <;> simp [h]

/-- a cut end sits near its original point, so node displacement and original
displacement differ by the vertical field only -/
theorem full_pull (C : Cut A W Q) (b : Fin 3 → ℝ) (i : Fin W.size) :
    pull (Cut.localG A W) b i ≤ (((Cut.localG A W).edge i).ne : ℝ) *
      (((((Cut.localG A W).node ((Cut.localG A W).edge i).hd).site.1 -
          ((Cut.localG A W).node ((Cut.localG A W).edge i).tl).site.1 : ℤ) : ℝ) * b 0 +
        ((((Cut.localG A W).node ((Cut.localG A W).edge i).hd).site.2 -
          ((Cut.localG A W).node ((Cut.localG A W).edge i).tl).site.2 : ℤ) : ℝ) * b 1 +
        (((Cut.localG A W).node ((Cut.localG A W).edge i).hd).time -
          ((Cut.localG A W).node ((Cut.localG A W).edge i).tl).time) * b 2) + 3*|b 2| := by
  have g := A.graph_ok W C.cover
  obtain ⟨r,s,p,l⟩ := g.ends i
  have n : |(((Cut.localG A W).edge i).ne:ℝ)| ≤ 1 := by
    rcases g.lab i with h|h|h <;> rw [h] <;> norm_num
  unfold pull
  dsimp only
  rw [← r,← s]
  generalize (((Cut.localG A W).edge i).ne:ℝ) = m at *
  generalize ((Cut.localG A W).node ((Cut.localG A W).edge i).hd).time = x at *
  generalize ((Cut.localG A W).node ((Cut.localG A W).edge i).tl).time = z at *
  generalize ((Cut.localG A W).edge i).hd₀.2 = x' at *
  generalize ((Cut.localG A W).edge i).tl₀.2 = z' at *
  have e : |(x'-z')-(x-z)| ≤ 3 := by
    norm_num [η] at p l
    rw [abs_le] at p l ⊢
    constructor <;> linarith [p.1,p.2,l.1,l.2]
  have k : m*((x'-z')*b 2) - m*((x-z)*b 2) ≤ 3*|b 2| := by
    refine (le_abs_self _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    calc |m| * (|(x'-z')-(x-z)| * |b 2|) ≤ 1*(3*|b 2|) :=
          mul_le_mul n (mul_le_mul_of_nonneg_right e (abs_nonneg _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  linarith

theorem tilt_cut (C : Cut A W Q) (b : Fin 3 → ℝ) :
    FHG.edgeXT G b ≤ FHG.edgeXT C.after.graph b +
      (FHG.edgeX Q 1 (Cut.localG A W) fun _ => b) + 3*|b 2| * FHG.nFull Q (Cut.localG A W) := by
  have l : (∑ i : Fin W.size, if FHG.Full Q (Cut.localG A W) i then pull G b (W.src i).2 else 0) ≤
      (FHG.edgeX Q 1 (Cut.localG A W) fun _ => b) + 3*|b 2| * FHG.nFull Q (Cut.localG A W) := by
    have c : 3*|b 2| * (FHG.nFull Q (Cut.localG A W):ℝ) =
        ∑ i : Fin W.size, if FHG.Full Q (Cut.localG A W) i then 3*|b 2| else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      rfl
    rw [c]
    unfold FHG.edgeX
    change _ ≤ (∑ i : Fin W.size, _) + _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : FHG.Full Q (Cut.localG A W) i
    · rw [if_pos h,if_pos h,if_pos h,← local_pull A W b i]
      exact full_pull C b i
    · rw [if_neg h,if_neg h,if_neg h,add_zero]
  rw [full_sum C (pull G b)] at l
  have e : FHG.edgeXT G b = FHG.edgeXT C.after.graph b +
      ∑ e, if Both d J Q G e then pull G b e else 0 := (left_sum (Q:=Q) (pull G b)).symm
  linarith

/-- the fixed factor of the graph measure -/
def prefac (G : FHG.Graph) (g : ℝ) (b : Fin 3 → ℝ) : ENNReal :=
  FHG.er (g^srcs G * Real.exp (FHG.edgeXT G b))

theorem prefac_cut (C : Cut A W Q) {g : ℝ} (hg : 0 ≤ g) (b : Fin 3 → ℝ) :
    prefac G g b ≤ prefac C.after.graph g b *
      FH.RiskF.expE (3*|b 2| * FHG.nFull Q (Cut.localG A W)) *
      FHG.er (g^FHG.nSrc Q (Cut.localG A W) *
        Real.exp (FHG.edgeX Q 1 (Cut.localG A W) fun _ => b)) := by
  unfold prefac FHG.er FH.RiskF.expE
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),src_cut C]
  refine ENNReal.ofReal_le_ofReal ?_
  have e := Real.exp_le_exp.mpr (tilt_cut C b)
  rw [Real.exp_add,Real.exp_add] at e
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg hg _)).trans_eq ?_
  rw [pow_add]
  ring

#print axioms src_cut
#print axioms tilt_cut
#print axioms prefac_cut
end P84T
