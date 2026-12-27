/-
  Only inherited unpinned clock actions can have close times.
  At the initial split, a given opposite face is never touched by a
  child carrying a raw face. Its times need no separation hypothesis.
-/
import FH.SH_RGsum
import FH.SH_AClose
noncomputable section
namespace FH.QG.SH.R
open FH FH.X FH.Fin
variable {P : Params} {Pal : Palette} {Q W : Box} {lam r : Record} {I : Finset Face}
    {q C : ℝ} {g : Face → Prop} {d : ℝ → ℝ}

def old (I : Finset Face) (a : Action) := a.f ∈ I ∧ a.kind ≠ .added
def fee (d : ℝ → ℝ) (I : Finset Face) (a : Action) :=
  if a.f ∈ I ∧ a.kind ≠ .added then d a.t else 0
def relevant (I : Finset Face) (f : Face) := f ∈ I ∨ NewF I f

structure Clock (P : Params) (q : ℝ) (lam : Record) (W : Box) (r : Record)
    (I : Finset Face) (g : Face → Prop) : Prop where
  paid : ∀ a ∈ r.acts, old I a → a.t ∈ lam.clock
  plane : ∀ a ∈ r.acts, g a.f → ∀ i ≤ 2 ^ lastLevel P.B W.s,
    q ≤ |a.t - tplane W (lastLevel P.B W.s) i|
  pair : r.acts.Pairwise fun a b => g a.f → g b.f →
    a.t ≠ b.t ∧ (old I a ∧ old I b ∨ q ≤ |a.t-b.t|)

theorem old_clock {a : Action} (ha : a ∈ lam.acts) (hk : a.kind ≠ .added) : a.t ∈ lam.clock :=
  List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using hk⟩, rfl⟩

theorem is_added {a : Action} (ha : a ∈ lam.acts) (hk : a.kind = .added) : a ∈ lam.added :=
  List.mem_filter.2 ⟨ha, by simpa using hk⟩

theorem root_clock (hQ : 0 < Q.s) (h3 : test3 P Q lam)
    (hraw : RawFrom P.B Q lam W r I) (hw : WellFormed W r)
    (hs : SepC Pal P C Q lam W r I) (hc : qAp P Q.s ≤ Q.s ^ (-C)) :
    Clock P (qAp P Q.s) lam W r I (relevant I) := by
  have mem : ∀ a ∈ r.acts, a.f ∈ I → a ∈ lam.acts := fun a ha hf =>
    (raw_sub hraw hw hs (l := [a]) (List.singleton_sublist.2 ha) hf (by simp)).subset (by simp)
  have clk : ∀ a ∈ r.acts, old I a → a.t ∈ lam.clock :=
    fun a ha ho => old_clock (mem a ha ho.1) ho.2
  have sr : ∀ a ∈ r.acts, NewF I a.f → ∀ b ∈ r.acts, b.f ∈ I → qAp P Q.s ≤ |a.t-b.t| :=
    fun a ha hf b hb hg => by
      by_cases hk : b.kind = .added
      · exact hc.trans (hs.stdAdded a ha hf b (is_added (mem b hb hg) hk))
      · exact hc.trans ((hs.std.1 a ha hf).1 _ (clk b hb ⟨hg,hk⟩))
  refine ⟨clk,fun a ha hf i hi => ?_,?_⟩
  · rcases hf with hf | hf
    · by_cases hk : a.kind = .added
      · exact hc.trans (hs.plane a (is_added ha hk) i hi)
      · obtain ⟨k,hk',e⟩ := hs.planes i hi
        rw [e]
        exact h3.2 _ (clk a ha ⟨hf,hk⟩) k hk'
    exact hc.trans ((hs.std.1 a ha hf).2 i hi)
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab hf hg
  have ha : a ∈ r.acts := hab.subset (by simp)
  have hb : b ∈ r.acts := hab.subset (by simp)
  refine ⟨List.pairwise_iff_forall_sublist.1 (times_ne hQ h3 hraw hw hs) hab hf hg,?_⟩
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · by_cases ka : a.kind = .added <;> by_cases kb : b.kind = .added
    · have h1 : ([a,b].filter fun a => a.kind = .added).Sublist r.added := hab.filter _
      rw [List.filter_eq_self.2 (by simp [ka,kb])] at h1
      exact .inr (hc.trans (List.pairwise_iff_forall_sublist.1 hs.self h1))
    · exact .inr (hc.trans (hs.clock a (is_added ha ka) _ (clk b hb ⟨hg,kb⟩)))
    · rw [abs_sub_comm]
      exact .inr (hc.trans (hs.clock b (is_added hb kb) _ (clk a ha ⟨hf,ka⟩)))
    · exact .inl ⟨⟨hf,ka⟩,⟨hg,kb⟩⟩
  · rw [abs_sub_comm]
    exact .inr (sr b hb hg a ha hf)
  · exact .inr (sr a ha hf b hb hg)
  · exact .inr (hc.trans (List.pairwise_iff_forall_sublist.1 hs.std.2 hab hf hg))

#print axioms root_clock
end FH.QG.SH.R
