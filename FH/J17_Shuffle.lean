/- Mark an arbitrary sublist, then integrate out the complement. -/
import FH.J17_Mask
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH.HX.Sh Classical
variable {E : Type} [Countable E] {n : ℕ}
  {G F : Multiset (ℝ × E) → ℝ≥0∞}


variable {a b : ℝ}

lemma choose_flag {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞}
    (f : MM F) (g : MM G)
    (h : ∀ n ts ev, ts ∈ Sx a b n →
      ∃ L ≤ ms ts ev, W n ts ev ≤ F L * G (ms ts ev)) :
    (∑' n, ∑' ev, ∫⁻ ts in Sx a b n, W n ts ev) ≤
      J a b (fun M => F (takeFlag M) * G (forget M)) := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  let u := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => Bool)).symm
  rw [← u.tsum_eq, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [tsum_fintype, ← lintegral_finset_sum _ fun c _ => flag_meas f g n (u (ev,c))]
  refine setLIntegral_mono' (Sx_meas _ _ _) fun ts ht => ?_
  obtain ⟨L,s,w⟩ := h n ts ev ht
  obtain ⟨y,py⟩ := mask ht.1 s
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ y))
  dsimp only
  rw [show takeFlag (ms ts (u (ev,y))) = L from py,forget_ms]
  exact w

lemma peel_flag {k l : ℕ} (s : Fin k → ℝ) (e : Fin k → E)
    (t : Fin l → ℝ) (e' : Fin l → E) :
    let M := ms s (fun i => (e i,true)) + ms t (fun i => (e' i,false))
    takeFlag M = ms s e ∧ forget M = ms s e + ms t e' := by
  dsimp only [takeFlag]
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr,
    add_zero,forget_ms]
  · refine ⟨rfl,?_⟩
    unfold forget
    rw [Multiset.map_add,ms_map,ms_map]
    rfl
  · simp [ms,isFlag]
  · simp [ms,isFlag]

lemma flag_eq (f : MM F) (g : MM G) :
    J a b (fun M => F (takeFlag M) * G (forget M)) =
      ∑' k : ℕ, ∑' e : Fin k → E, ∫⁻ s in Sx a b k, F (ms s e) *
        J a b (fun M => G (ms s e + M)) := by
  unfold J
  rw [shuffle (fun M => F (takeFlag M) * G (forget M)) (flag_meas f g) a b (fun e : E × Bool => e.2 = true)]
  let q1 : E ≃ {e : E × Bool // e.2 = true} :=
    ⟨fun e => ⟨(e,true),rfl⟩,fun e => e.1.1,fun _ => rfl,fun ⟨⟨e,c⟩,h⟩ => by cases h;rfl⟩
  let q2 : E ≃ {e : E × Bool // ¬e.2 = true} :=
    ⟨fun e => ⟨(e,false),by simp⟩,fun e => e.1.1,fun _ => rfl,fun ⟨⟨e,c⟩,h⟩ => by
      cases c; exacts [rfl,absurd rfl h]⟩
  refine tsum_congr fun k => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin k)) q1).tsum_eq]
  refine tsum_congr fun e => lintegral_congr fun s => ?_
  refine Eq.trans ?_ (J_mul (a := a) (b := b) (g.addl s e) (F (ms s e)))
  refine tsum_congr fun l => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin l)) q2).tsum_eq]
  refine tsum_congr fun e' => lintegral_congr fun t => ?_
  exact congrArg₂ (fun u v => F u * G v) (peel_flag s e t e').1 (peel_flag s e t e').2

end FH.J17
#print axioms FH.J17.flag_eq
