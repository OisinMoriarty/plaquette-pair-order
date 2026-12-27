/-
  Round a real correction on the restricted graph. Rounding is on
  the entire cube so every even or odd physical mass is admissible.
-/
import FH.SH_AGraph
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin FH.QG.SH.B Finset
variable {v : V8} {g : Face} {d : V8 → ℤ} {a : E12 → ℝ}

structure Controlled (g : Face) (d : V8 → ℤ) (a : E12 → ℝ) (f : E12 → ℤ) : Prop where
  bal : ∀ v, out f v = d v
  gross : ∀ e, |(f e : ℝ) - a e| ≤ 1 + ∑ v, |(d v : ℝ) - out a v|
  inner : ∀ v, tch v g → ∀ i, let e := spoke v i
    |(f e : ℝ) - a e| ≤ 1 + if i = axis g then |(d v : ℝ) - out a v| else 0

theorem single_flow (t : E12 → ℝ) (hv : tch v g) :
    |dv (rails g) (es 0) (es 1) t v| = |t (spoke v (axis g))| := by
  have e := dv_one (src := es 0) (tgt := es 1) (f := t) (g := fun _ => 0) (spoke_mem g v) v
    (fun _ hm hn he => (hn (rails_only hv hm he)).elim)
  rcases at_spoke v (axis g) with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [e] <;> simp [a,b,dv]

theorem constrained (g : Face) (d : V8 → ℤ) (hd : ∑ v, d v = 0) (a : E12 → ℝ) :
    ∃ f, Controlled g d a f := by
  let r : V8 → ℝ := fun v => (d v : ℝ) - out a v
  have h0 : ∑ v, r v = 0 := by
    simp only [r, ← out_dv, sum_sub_distrib, sum_dv conn8.hs conn8.ht, sub_zero]
    exact_mod_cast hd
  obtain ⟨t, h1, h2⟩ := tree_correction (rails_conn g) r h0
  let t' := fun e => if e ∈ rails g then t e else 0
  have vol (v) : dv univ (es 0) (es 1) t' v = r v := by
    rw [dv_sub (subset_univ (rails g)) (fun e _ hn => by simp [t', hn])]
    exact (dv_congr (fun e he => if_pos he) v).trans (h1 v (mem_univ v))
  have total (v) : dv univ (es 0) (es 1) (fun e => a e + t' e) v = (d v : ℝ) := by
    rw [dv_add, vol, out_dv]
    unfold r
    ring
  obtain ⟨f,hf,hb⟩ := FH.Fin.D_6_1 univ (es 0) (es 1) (fun e => a e + t' e) fun v => ⟨d v, (total v).symm⟩
  have sz (e) : |(f e : ℝ) - a e| ≤ 1 + |t' e| := by
    have h := abs_sub_le_one_of_floor_or_ceil (hf e (mem_univ e))
    rw [show (f e : ℝ) - a e = ((f e : ℝ) - (a e + t' e)) + t' e by ring]
    exact (abs_add_le _ _).trans (add_le_add_right h _)
  refine ⟨f, fun v => ?_, fun e => ?_, fun v hv i => ?_⟩
  · rw [← out_dv]
    exact_mod_cast (hb v).trans (total v)
  · refine (sz e).trans (add_le_add_left ?_ _)
    unfold t'
    split
    · exact h2 e
    · rw [abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
  · refine (sz _).trans (add_le_add_left ?_ _)
    split
    next hi =>
      subst i
      rw [show t' (spoke v (axis g)) = t _ from if_pos (spoke_mem g v), ← single_flow t hv, h1 v (mem_univ _)]
    next hi =>
      have hn : spoke v i ∉ rails g := by
        intro hm
        have he : es 0 (spoke v i) = v ∨ es 1 (spoke v i) = v := (at_spoke v i).imp And.left And.left
        have e := congrArg Prod.fst (rails_only hv hm he)
        rw [spoke_axis, spoke_axis] at e
        exact hi e
      simp [t', hn]

#print axioms constrained
end FH.QG.SH.A
