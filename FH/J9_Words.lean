/- The word sum charges each chosen record just once, even if several
   choices of the exterior half induce the same prescribed actions. -/
import FH.J9_Test
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

variable {T : Set (Fin d.n → ℝ)} {e : Fin n → FreeEvent} {ts : Fin n → ℝ}
local notation "I" => FH.HX.Sh.ind

lemma word_ticket (h : FH.KQ.Sup S Φ) :
    (∑' c : Wd B.sites, I (Match B lam d T (lst ts e) c.1.1 c.1.2) *
      FHG.Zo S.P 0 b Φ .open_ B (recP B lam (lst ts e) c.1.1 c.1.2)) ≤
    table S b B d T n e ts := by
  classical
  by_cases hx : ∃ c : Wd B.sites, Match B lam d T (lst ts e) c.1.1 c.1.2
  · obtain ⟨c,hc⟩ := hx
    rw [tsum_eq_single c]
    · rw [ind_t hc,one_mul,table_at hc,FH.KQ.zfree_zo h]
    · intro w hw
      have no : ¬ Match B lam d T (lst ts e) w.1.1 w.1.2 :=
        fun x => hw (Subtype.ext ((words x).trans (words hc).symm))
      rw [ind_f no,zero_mul]
  · push_neg at hx
    simp only [ind_f (hx _),zero_mul,tsum_zero,zero_le]

lemma pick_le (B : Box) (lam : Record) (F : Finset ℕ) (dat : ℕ → CoreDatum)
    (G : ∀ i, Set (Fin (dat i).n → ℝ)) (L : List Ev) (u v : Word) :
    pick B lam F dat G L u v ≤
      ∑ i ∈ F, I (Match B lam (dat i) (G i) L u v) := by
  unfold pick
  by_cases h : ∃ i ∈ F, Match B lam (dat i) (G i) L u v
  · rw [ind_t h]
    obtain ⟨i,hi,h⟩ := h
    exact (ind_t h).symm.le.trans (Finset.single_le_sum (f := fun i =>
      I (Match B lam (dat i) (G i) L u v)) (fun _ _ => zero_le _) hi)
  · rw [ind_f h]; exact zero_le _

lemma words_up (h : FH.KQ.Sup S Φ) :
    (∑' c : Wd B.sites, pick B lam F dat G (lst ts e) c.1.1 c.1.2 *
      FHG.Zo S.P 0 b Φ .open_ B (recP B lam (lst ts e) c.1.1 c.1.2)) ≤
    ∑ i ∈ F, table S b B (dat i) (G i) n e ts := by
  refine le_trans ?_ (Finset.sum_le_sum (s := F) (fun i _ =>
    word_ticket (B := B) (lam := lam) (d := dat i) (T := G i) (b := b) (ts := ts) (e := e) h))
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact ENNReal.tsum_le_tsum fun c => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_right' (pick_le B lam F dat G (lst ts e) c.1.1 c.1.2) _

end FH.J9
#print axioms FH.J9.words_up
