/-
  Moving free actions past graph actions is valid off a finite family of times. Ties among prescribed actions retain their original order.
-/
import FH.SH_MNode
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {Q B : Box} {G : Graph} {x : Site} {L T ℓ : List Ev} {lam : Record}

def away (G : Graph) (ℓ : List Ev) := ∀ y ∈ ℓ, ∀ v, y.1 ≠ (G.node v).time
def events (lam : Record) (Q : Box) (G : Graph) (ℓ : List Ev) :=
  chron (lam.timed ++ nodes Q G ++ ℓ.map tmE)
def plain (lam : Record) := ∀ a ∈ lam.acts, a.kind = .half

theorem no_caps (h : plain lam) (Q : Box) (G : Graph) :
    presG Q lam G = lam.timed ++ nodes Q G := by
  have he : lam.acts.filter (fun a => a.kind ≠ .cap) = lam.acts :=
    List.filter_eq_self.2 fun a ha => by simp [h a ha]
  unfold presG
  rw [he]
  rfl

theorem half_plain (h : plain lam) (B : Box) (L : List Ev) (u v : Word) :
    plain (recP B lam L u v) := by
  intro a ha
  rcases List.mem_append.1 ha with h' | h'
  · exact h a (List.mem_of_mem_filter h')
  obtain ⟨y,-,hy⟩ := List.mem_flatMap.1 h'
  unfold hv1 at hy
  cases h : y.2 with
  | pin => rw [h] at hy; simp at hy
  | move =>
    rw [h] at hy
    dsimp only at hy
    split_ifs at hy <;> simp at hy <;> rw [hy]

theorem node_fib (Q : Box) (lam : Record) (h : away G ℓ) (x : Site) (t : ℝ) :
    (alx x (events lam Q G ℓ)).filter (fun q => decide (q.1 = t)) =
      (alx x (chron (lam.timed ++ ℓ.map tmE))).filter (fun q => decide (q.1 = t)) ++
      alx x (fib t (nodes Q G)) := by
  unfold events
  rw [alx_chron,alx_chron,fib_append,fib_append,fib_append,alx_append,alx_append,alx_append]
  by_cases ht : ∃ v, t = (G.node v).time
  · obtain ⟨v,rfl⟩ := ht
    have he : fib (G.node v).time (ℓ.map tmE) = [] := by
      refine List.filter_eq_nil_iff.2 fun a ha => ?_
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 ha
      exact fun ht => h y hy v (of_decide_eq_true ht)
    rw [he];simp [alx]
  · have he : fib t (nodes Q G) = [] := by
      refine List.filter_eq_nil_iff.2 fun a ha ht' => ?_
      obtain ⟨v,-,he,-⟩ := node_in ha
      exact ht ⟨v,(of_decide_eq_true ht').symm.trans he⟩
    rw [he];simp [alx]

open Classical in
theorem marked_site (hx : x ∈ B.sites)
    (sub : B.sites ⊆ Q.sites ∧ Q.t0 ≤ B.t0 ∧ B.t1 ≤ Q.t1)
    (hL : ∀ y ∈ L, ¬ inP B y.1 y.2)
    (hT : ∀ y ∈ T, inP B y.1 y.2 ∨ (B.t0 < y.1 ∧ y.1 < B.t1 → ∀ u ∈ y.2.units, u.x ∉ B.sites))
    (u v : Word) {Fi : List Ev} (hF : (ℓ.map tmE).Perm (L.map tmE ++ T.map tmE))
    (hFi : (Fi.map tmE).Perm ((T.filter fun y => inP B y.1 y.2).map tmE))
    (dF : (ℓ.map tmE).Pairwise fun a b => a.t ≠ b.t)
    (dFi : (Fi.map tmE).Pairwise fun a b => a.t ≠ b.t)
    (ha : away G ℓ) (hi : away G Fi) :
    alx x (events (recP B lam L u v) B G Fi) =
      (alx x (events lam Q G ℓ)).filter fun q => decide (B.t0 < q.1 ∧ q.1 < B.t1) := by
  have e := al_piece (lam:=lam) hx hL hT u v hF hFi dF dFi
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x) ((alx_sorted (chron_so _) x).filter _) fun t => ?_
  rw [List.filter_comm,node_fib _ _ hi,node_fib _ _ ha,List.filter_append,e,List.filter_comm]
  congr 1
  unfold fib
  rw [alx_filter x _ (fun s => decide (s=t)),alx_filter x _ (fun s => decide (s=t)),
    node_site hx sub,List.filter_comm]

open Classical in
theorem marked_out (hx : x ∉ B.sites) (u v : Word) {Fi : List Ev}
    (hFi : (Fi.map tmE).Perm ((T.filter fun y => inP B y.1 y.2).map tmE)) (ha : away G Fi) :
    alx x (events (recP B lam L u v) B G Fi) = [] := by
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x) (by simp [So']) fun t => ?_
  rw [node_fib _ _ ha,al_out hx u v hFi,List.filter_nil,List.nil_append]
  unfold alx
  rw [List.filter_eq_nil_iff.2 fun a h h' => ?_,List.map_nil]
  obtain ⟨u,hu,e⟩ := of_decide_eq_true h'
  exact hx (e ▸ node_o (List.mem_of_mem_filter h) u hu)

#print axioms marked_site
#print axioms marked_out
end FH.QG.SH.MF
