/-
  Each marked trajectory splits into trajectories with unrestricted inherited walls, preserving its words strictly inside each box.
-/
import FH.SH_MPotential
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open Classical in
def part (Q : Box) (ℓ : List Ev) : List Ev :=
  ℓ.filter fun y => inP Q y.1 y.2

def act (Q : Box) (lam : Record) (G : Graph) (L ℓ : List Ev) (u v : Word) :=
  events (recP Q lam L u v) Q G (part Q ℓ)

def Valid (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev) : Prop :=
  (∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run (events lam Q G ℓ) lam.wlo = some v ∧
    ∀ x ∈ Q.sites, v x = lam.whi x

structure Paths (I : Finset ι) (B : ι → Box) (Q : Box) (lam : Record)
    (G : Graph) (L ℓ : List Ev) (u v : ι → Word) : Prop where
  out : ∀ i ∈ I, ∀ x, x ∉ (B i).sites → u i x = .e ∧ v i x = .e
  ok : ∀ i ∈ I, Valid (B i) (recP (B i) lam L (u i) (v i)) G (part (B i) ℓ)
  word : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 →
    wordAt (u i) (act (B i) lam G L ℓ (u i) (v i)) t x = wordAt lam.wlo (events lam Q G ℓ) t x
  agree : ∀ i ∈ I, ∀ X, Str (B i) X → AgreeOn X ⟨lam.wlo,events lam Q G ℓ⟩
    ⟨u i,act (B i) lam G L ℓ (u i) (v i)⟩

open Classical in
theorem paths (D : Dv I B Q S) (hs : Srt ℓ) (ha : away G ℓ)
    (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (h0 : Valid Q lam G ℓ) :
    ∃ u v : ι → Word, Paths I B Q lam G L ℓ u v := by
  let l := events lam Q G ℓ
  obtain ⟨hok,v₀,hr,hv⟩ := h0
  have so : So' Timed.t l := chron_so _
  let u : ι → Word := fun i => rst (B i).sites (wordAt lam.wlo l (B i).t0)
  let Fi := fun i => part (B i) ℓ
  let li i (v : Word) := act (B i) lam G L ℓ (u i) v
  have pd : ∀ {ℓ' : List Ev}, ℓ'.Sublist ℓ → (ℓ'.map tmE).Pairwise fun a b => a.t ≠ b.t :=
    fun h => List.pairwise_map.2 ((hs.sublist h).imp fun h => h.ne)
  let Ml := ℓ.filter fun y => ¬ Cr I B y.1 y.2
  have pF : (ℓ.map tmE).Perm (L.map tmE ++ Ml.map tmE) := by
    refine ((List.filter_append_perm (fun y : Ev => decide (Cr I B y.1 y.2)) ℓ).symm.map tmE).trans ?_
    rw [List.map_append]
    refine (hL.symm.map tmE).append ?_
    simp only [Ml,decide_not]
    exact List.Perm.refl _
  have pFi : ∀ i ∈ I, Fi i = Ml.filter fun y => inP (B i) y.1 y.2 := fun i hi => by
    simp only [Fi,Ml,part]
    rw [List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,fun h' => h' i hi h⟩,fun h => h.1⟩
  have hL' : ∀ i ∈ I, ∀ y ∈ L, ¬ inP (B i) y.1 y.2 :=
    fun i hi y hy => (of_decide_eq_true (List.mem_filter.1 (hL.mem_iff.1 hy)).2) i hi
  have hM : ∀ i ∈ I, ∀ y ∈ Ml, inP (B i) y.1 y.2 ∨
      ((B i).t0 < y.1 ∧ y.1 < (B i).t1 → ∀ u ∈ y.2.units, u.x ∉ (B i).sites) := fun i hi y hy => by
    have h := of_decide_eq_true (List.mem_filter.1 hy).2
    unfold Cr at h
    push_neg at h
    obtain ⟨j,hj,h⟩ := h
    by_cases hij : i = j
    · subst hij; exact Or.inl h
    · exact Or.inr fun ht u hu hx => hij (D.dis i hi j hj u.x y.1 hx ht (h.1 u hu) h.2)
  have ha' : ∀ i, away G (Fi i) := fun _ _ hy => ha _ (List.mem_of_mem_filter hy)
  have hA : ∀ i ∈ I, ∀ v, ∀ x ∈ (B i).sites, alx x (li i v) =
      (alx x l).filter fun q => decide ((B i).t0 < q.1 ∧ q.1 < (B i).t1) :=
    fun i hi v x hx => marked_site hx (D.sub i hi) (hL' i hi) (hM i hi) (u i) v pF
      (by rw [← pFi i hi]) (pd (List.Sublist.refl _)) (pd List.filter_sublist) ha (ha' i)
  have hO : ∀ i ∈ I, ∀ v, ∀ x, x ∉ (B i).sites → alx x (li i v) = [] :=
    fun i hi v x hx => marked_out (T:=Ml) hx (u i) v (by rw [← pFi i hi]) (ha' i)
  have hu : ∀ i, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun _ _ hx => if_pos hx
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  have ex : ∀ i, ∃ V, i ∈ I → run (li i (u i)) (u i) = some V := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨V,hV⟩ := piece_run so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i))
      exact ⟨V,fun _ => hV⟩
    · exact ⟨u i,fun h => absurd h hi⟩
  choose V hV using ex
  refine ⟨u,V,?_,?_,?_,?_⟩
  · intro i hi x hx
    have e := (run_ch _ _ _).1 (hV i hi) x
    rw [hO i hi (u i) x hx] at e
    have he : u i x = V i x := Option.some.inj e
    rw [← he]
    exact ⟨if_neg hx,if_neg hx⟩
  · intro i hi
    exact ⟨fun y hy => ok_in (of_decide_eq_true (List.mem_filter.1 hy).2)
        (hok y (List.mem_of_mem_filter hy)), V i,hV i hi,fun _ _ => rfl⟩
  · exact fun i hi x hx t h1 h2 => piece_word so (chron_so _) hr (hlt i) (hu i)
      (hA i hi (V i)) (hO i hi (V i)) hx h1.le h2
  · exact fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i)
      (hA i hi (V i)) (hO i hi (V i)) hX

#print axioms paths
end FH.QG.SH.MF
