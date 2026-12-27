/-
The canonical glued history for an unmarked torus filling, almost-everywhere freedom
from exterior collisions, and exact interior amplitude including all pin factors.
-/
import FH.Proof_Kernel
import FH.R6_C2w
import FH.HX_WS
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}

def Fresh (e : ExB d J) (ts : Fin n → ℝ) :=
  ∀ i, ∀ a ∈ acs e.2.2.1, ts i ≠ a.1

omit [NeZero J] in
theorem fresh_ae (e : ExB d J) (n : ℕ) : ∀ᵐ t : Fin n → ℝ, Fresh e t := by
  let S : Set ℝ := Set.range e.2.2.1.2
  have hS : S.Countable := Set.countable_range _
  refine (FH.HX.Sh.ne_ae' hS).mono fun t ht i a ha he => ?_
  obtain ⟨j,rfl⟩ := mem_acs'.mp ha
  exact ht i ⟨j,he.symm⟩

def adds (d : ℕ) [NeZero d] (ev : Fin n → Ev0 Q) (ts : Fin n → ℝ) :=
  List.ofFn fun i => (ts i,(Sum.inl (redE0 d (ev i)) : Ac d))

theorem adds_mem {a : ℝ × Ac d} {ev : Fin n → Ev0 Q} :
    a ∈ adds d ev ts ↔ ∃ i, (ts i,(Sum.inl (redE0 d (ev i)) : Ac d)) = a :=
  List.mem_ofFn

omit [NeZero J] in
theorem adds_in {ev : Fin n → Ev0 Q} (h : ts ∈ Ti Q J n) {a : ℝ × Ac d}
    (ha : a ∈ adds d ev ts) : inA Q J a := by
  obtain ⟨i,rfl⟩ := adds_mem.mp ha
  exact ⟨h.2 i,red_inside _ _⟩

theorem adds_uniq {ev : Fin n → Ev0 Q} (h : Function.Injective ts) {a b : ℝ × Ac d}
    (ha : a ∈ adds d ev ts) (hb : b ∈ adds d ev ts) (he : a.1 = b.1) : a = b := by
  obtain ⟨i,rfl⟩ := adds_mem.mp ha
  obtain ⟨j,rfl⟩ := adds_mem.mp hb
  rw [h he]

omit [NeZero J] in
theorem fresh_ne {ev : Fin n → Ev0 Q} (hf : Fresh e ts) {a b : ℝ × Ac d}
    (ha : a ∈ adds d ev ts) (hb : b ∈ acs e.2.2.1) : a.1 ≠ b.1 := by
  obtain ⟨i,rfl⟩ := adds_mem.mp ha
  exact hf i b hb

theorem joined_can (h : Rok V.1 e) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) : Can J (joined V e ev w ts) := by
  classical
  have he : unB (∅ : Finset (MkB d J)) = [] := by simp [unB]
  unfold joined glu
  rw [he,List.append_nil]
  refine can_mk (l:=acs e.2.2.1 ++ adds d ev ts) ?_ ?_ ?_ ?_
  · refine List.nodup_append.mpr ⟨(srt_pw h.can).imp fun q r => q.ne (congrArg key r),?_,?_⟩
    · apply List.nodup_ofFn.mpr
      exact fun i j hij => ht.1.2.injective (congrArg Prod.fst hij)
    · exact fun _ hm _ hk heq => fresh_ne hf hk hm (congrArg Prod.fst heq.symm)
  · intro a ha
    rcases List.mem_append.mp ha with he|hi
    · obtain ⟨i,rfl⟩ := mem_acs'.mp he
      exact h.can.tm i
    · obtain ⟨i,rfl⟩ := adds_mem.mp hi
      exact ht.1.1 i
  · intro a ha
    rcases List.mem_append.mp ha with he|hi
    · obtain ⟨i,rfl⟩ := mem_acs'.mp he
      exact h.can.gd i
    · obtain ⟨_,rfl⟩ := adds_mem.mp hi
      trivial
  · intro a ha b hb hab ht'
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨i,rfl⟩ := mem_acs'.mp ha
      obtain ⟨j,rfl⟩ := mem_acs'.mp hb
      exact h.can.dj i j (fun hij => hab (by rw [hij])) ht'
    · exact False.elim (fresh_ne hf hb ha ht'.symm)
    · exact False.elim (fresh_ne hf ha hb ht')
    · exact False.elim (hab (adds_uniq ht.1.2.injective ha hb ht'))

theorem joined_perm (V : CbB d J) (e : ExB d J)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (ts : Fin n → ℝ) :
    (acs (joined V e ev w ts)).Perm (acs e.2.2.1 ++ adds d ev ts) := by
  have h := acs_glu V.1 ∅ e (label V ev w) ts
  rw [show unB (∅ : Finset (MkB d J)) = [] by simp [unB],List.append_nil] at h
  exact h

theorem joined_mem {a : ℝ × Ac d} :
    a ∈ acs (joined V e ev w ts) ↔ a ∈ acs e.2.2.1 ∨ a ∈ adds d ev ts := by
  rw [(joined_perm V e ev w ts).mem_iff,List.mem_append]

theorem exterior_mem (ht : ts ∈ Ti V.1 J n) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d)
    {a : ℝ × Ac d} (ha : ¬ inA V.1 J a) :
    a ∈ acs (joined V e ev w ts) ↔ a ∈ acs e.2.2.1 := by
  rw [joined_mem]
  exact or_iff_left (fun m => ha (adds_in ht m))

open Classical in
theorem joined_amp (P : Params) (g : ℝ) (h : Rok V.1 e) (ht : ts ∈ Ti V.1 J n)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) :
    let ω := joined V e ev w ts
    (∏ i, if inA V.1 J (ω.2 i,ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) =
       ∏ i, amplitude P g (ev i).1 := by
  let f := fun a : ℝ × Ac d => if inA V.1 J a then am P g a.2 else (1:ℝ)
  have he : ((acs e.2.2.1).map f).prod = 1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact if_neg (h.out b hb)
  change (∏ i, f ((joined V e ev w ts).2 i,(joined V e ev w ts).1.2.2 i)) = _
  rw [pr_acs _ f,((joined_perm V e ev w ts).map f).prod_eq,List.map_append,List.prod_append,he,
    one_mul,adds,List.map_ofFn,List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (if_pos (show inA V.1 J (ts i,(Sum.inl (redE0 d (ev i)) : Ac d))
    from ⟨ht.2 i,red_inside d (ev i)⟩)).trans (red_amp d P g (ev i))

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.joined_can
#print axioms FH.RiskH.Bridge.joined_amp
