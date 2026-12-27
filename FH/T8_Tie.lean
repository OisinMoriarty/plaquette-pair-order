/-
Allow simultaneous wall actions at distinct sites in the lower bound by an explicit family of histories. At any one site the order is still strict.
-/
import FH.T8_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

open FH.HX.Cu FH.R4

def precedes (a b : Timed) : Prop := a.t < b.t ∨
  (a.t ≤ b.t ∧ ∀ u ∈ a.us, ∀ v ∈ b.us, u.x ≠ v.x)

def ready (x y : It) : Prop := blt x y ∨
  ∃ a b, x = .act a ∧ y = .act b ∧ precedes a b

def produces (x : It) (a : Timed) : Prop := x.has a.t ∧ ∀ b, x = .act b → a = b

theorem agree {l l' : List Timed} (perm : l'.Perm l) (ord : l'.Pairwise precedes)
    {w v : Word} (hr : run l' w = some v) : run (chron l) w = some v := by
  rw [run_iff] at hr ⊢
  intro x
  have hs : (alx x l').Pairwise fun a b => a.1 < b.1 := by
    unfold alx
    rw [List.pairwise_map, List.pairwise_filter]
    refine ord.imp fun {a b} h ha hb => ?_
    rcases h with h|⟨h,ne⟩
    · exact h
    obtain ⟨u,hu,h1⟩ := of_decide_eq_true ha
    obtain ⟨v,hv,h2⟩ := of_decide_eq_true hb
    exact absurd (h1.trans h2.symm) (ne u hu v hv)
  have hp : (alx x (chron l)).Perm (alx x l') :=
    (((FH.Fin.chron_perm l).trans perm.symm).filter _).map _
  have hne : (alx x l').Pairwise fun a b => a.1 ≠ b.1 := hs.imp fun h => h.ne
  have hne' := hp.symm.pairwise hne (fun h => h.symm)
  have hle : (alx x (chron l)).Pairwise fun a b => a.1 ≤ b.1 := alx_sorted (chron_so l) x
  have hlt : (alx x (chron l)).Pairwise fun a b => a.1 < b.1 := (hle.and hne').imp fun h => lt_of_le_of_ne h.1 h.2
  haveI : IsAntisymm Al fun a b => a.1 < b.1 :=
    ⟨fun a b h h' => absurd (h.trans h') (lt_irrefl _)⟩
  rw [TV_alx, List.eq_of_perm_of_sorted hp hlt hs, ←TV_alx]
  exact hr x

theorem produced : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l →
    ∀ y ∈ inst p l, ∃ x ∈ p, produces x y
  | [], _, _, y, h => by simp [inst] at h
  | .act a :: p, l, f, y, h => by
    simp only [inst, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨.act y, List.mem_cons_self, rfl,fun b e => It.act.inj e⟩
    obtain ⟨x,hx,g⟩ := produced p l f y h
    exact ⟨x,List.mem_cons_of_mem _ hx,g⟩
  | .fr e lo hi :: p, l, f, y, h => by
    cases f with
    | cons f1 f2 =>
      simp only [inst, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_,List.mem_cons_self,f1,fun _ he => by cases he⟩
      obtain ⟨x,hx,g⟩ := produced p _ f2 y h
      exact ⟨x,List.mem_cons_of_mem _ hx,g⟩

theorem precedes_of {x y : It} {a b : Timed} (h : ready x y) (ha : produces x a) (hb : produces y b) : precedes a b := by
  rcases h with h|⟨a',b',e,f,g⟩
  · exact .inl (h _ _ ha.1 hb.1)
  · rw [ha.2 _ e,hb.2 _ f]; exact g

theorem inst_sorted : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l →
    p.Pairwise ready → (inst p l).Pairwise precedes
  | [], _, _, _ => List.Pairwise.nil
  | .act a :: p, l, f, h => by
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.2 ⟨fun y hy => ?_,inst_sorted p l f h2⟩
    obtain ⟨x,hx,g⟩ := produced p l f y hy
    exact precedes_of (h1 x hx) ⟨rfl,fun _ e => It.act.inj e⟩ g
  | .fr e lo hi :: p, l, f, h => by
    cases f with
    | cons f1 f2 =>
      obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.2 ⟨fun y hy => ?_,inst_sorted p _ f2 h2⟩
      obtain ⟨x,hx,g⟩ := produced p _ f2 y hy
      exact precedes_of (h1 x hx) ⟨f1,fun _ e => by cases e⟩ g

theorem free_sorted : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l →
    p.Pairwise ready → l.Pairwise (· < ·)
  | [], l, f, _ => by cases f; exact List.Pairwise.nil
  | .act a :: p, l, f, h => free_sorted p l f (List.pairwise_cons.mp h).2
  | .fr e lo hi :: p, l, f, h => by
    cases f with
    | cons f1 f2 =>
      obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.2 ⟨fun y hy => ?_,free_sorted p _ f2 h2⟩
      obtain ⟨x,hx,g⟩ := frs_has p _ f2 y hy
      rcases h1 x hx with h|⟨_,_,he,_⟩
      · exact h _ _ f1 g
      · cases he

end FH.T8
