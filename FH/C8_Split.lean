/-
Disintegrate the history expansion first over crossings of the core.
For each fixed datum the remaining integral can use its own grid, words and time windows.
-/
import FH.C8_Fixed
import FH.Q_OpA
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {T₀ : Set ℝ} {lev : ι → ℕ}
  {S : State} {e : Ext} {lam : Record} {W₀ : ℝ → Word}

def rest (S : State) (e : Ext) (Q Qc : Box) (lam : Record) (L : List Ev) :=
  J Q.t0 Q.t1 (fun M => HX.Sh.ind (∀ x ∈ M, ¬ Kc Qc x.1 x.2) *
    wt S e Q lam ((L : Multiset Ev) + M))

def endpoints (W : ℝ → Word) (lam : Record) (L : List Ev) (B : Box) :=
  recP B lam L (W B.t0) (W B.t1)

variable {n m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
  {i₀ : ι} {Sl : Set (Fin m → ℝ)}

def passes (I : Finset ι) (B : ι → Box) (Q : Box) (T₀ : Set ℝ) (t : ℝ) (u : FreeEvent) :=
  u.ok Q.sites ∧ u.isPin = false ∧ Q.t0 < t ∧ t < Q.t1 ∧ t ∉ T₀ ∧ Cr I B t u

theorem list_amp (P : Params) (L : List Ev) (h : ∀ y ∈ L, y.2.isPin = false) :
    (L.map (ampL P 0 z3)).prod = (P.τ / 2) ^ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ampz _ _ (h a (by simp)), ih (fun b hb => h b (by simp [hb])),
      List.length_cons, pow_succ']

theorem mono_times {ts : Fin n → ℝ} {t : Fin m → ℝ} (a : StrictMono ts) (b : StrictMono t)
    (hc : ∀ j i, t j ≠ ts i) (ev : Fin n → FreeEvent) (p : Fin m → FreeEvent) :
    ((lst ts ev ++ lst t p).map Prod.fst).Nodup := by
  simp only [List.map_append, lst, List.map_ofFn, List.nodup_append, List.nodup_ofFn]
  refine ⟨a.injective, b.injective, ?_⟩
  simp only [List.mem_ofFn, Set.mem_range]
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
  exact (hc j i).symm

/-- The inner shuffle may select new event labels and slots after the core data. -/
theorem split (T : Lay I B Q T₀ lev) (hi : i₀ ∈ I)
    (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ)
    (w0 : ∀ x ∈ Q.sites, W₀ Q.t0 x = lam.wlo x) (w1 : ∀ x ∈ Q.sites, W₀ Q.t1 x = lam.whi x)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ T₀)
    (he : e.ok Q lam) (a : StrictMono ts) (c : ∀ i, passes I B Q T₀ (ts i) (ev i))
    (p : Fin m → FreeEvent) (hSl : MeasurableSet Sl)
    (hs : ∀ t ∈ Sl, StrictMono t ∧ ∀ j, passes I B Q T₀ (t j) (p j) ∧
      ¬ Kc (B i₀) (t j) (p j) ∧ ∀ i, t j ≠ ts i)
    (H : ℝ≥0∞)
    (h : ∀ t ∈ Sl, H ≤ ∏ i ∈ I, Zfree S 0 .open_ (B i)
      (endpoints W₀ lam (lst ts ev ++ lst t p) (B i))) :
    er (Real.exp (-loss S I B)) * er ((S.P.τ / 2) ^ (n + m)) * H * volume Sl ≤
    rest S e Q (B i₀) lam (lst ts ev) := by
  classical
  have hG : MM (wt S e Q lam) := wk_mm hP hM _ _ _ _ _
  have hw := (hG.addl ts ev).indmul (p := fun t u => ¬ Kc (B i₀) t u)
    (fun u => (Kc_meas _ u).compl)
  rw [rest, lst_ms, shuffleT hw _ _ (Cr_meas I B)]
  refine le_trans ?_ (ENNReal.le_tsum m)
  refine le_trans ?_ (ENNReal.le_tsum p)
  refine le_trans ?_ (lintegral_mono_set (s := Sl) fun t ht =>
    ⟨(hs t ht).1, fun j => ⟨((hs t ht).2 j).1.2.2.1, ((hs t ht).2 j).1.2.2.2.1⟩⟩)
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hSl fun t ht => ?_
  obtain ⟨b, d⟩ := hs t ht
  rw [ind_t fun j => (d j).1.2.2.2.2.2, one_mul]
  let L := lst ts ev ++ lst t p
  have hx : ∀ y ∈ L, passes I B Q T₀ y.1 y.2 := by
    intro y hy
    rcases List.mem_append.1 hy with m1|m2
    · exact (lst_forall (p := fun y => passes I B Q T₀ y.1 y.2)).2 c y m1
    · exact (lst_forall (p := fun y => passes I B Q T₀ y.1 y.2)).2 (fun j => (d j).1) y m2
  have k := fixed T hP hM hE w0 w1 hU he L (fun y hy => (hx y hy).1)
    (mono_times a b (fun j => (d j).2.2) ev p) (fun y hy => (hx y hy).2.2)
  rw [list_amp _ _ (fun y hy => (hx y hy).2.1), show L.length = n + m by simp [L, lst]] at k
  refine (mul_le_mul_left' (h t ht) _).trans (k.trans ?_)
  refine J_le Set.countable_empty fun n' t' ev' _ _ => ?_
  by_cases hg : ∀ x ∈ ms t' ev', ¬ Cr I B x.1 x.2
  swap; · rw [ind_f hg, zero_mul]; exact zero_le _
  have hk : ∀ x ∈ ms t p + ms t' ev', ¬ Kc (B i₀) x.1 x.2 := by
    intro y hy
    rcases Multiset.mem_add.1 hy with h1 | h2
    · exact (ms_forall (p := fun u v => ¬ Kc (B i₀) u v)).2 (fun j => (d j).2.1) y h1
    · exact fun h' => hg y h2 (T.D.kc hi h')
  simp only [L, ind_t hk, one_mul, ← Multiset.coe_add, lst_ms, add_assoc]
  exact le_rfl
end FH.C8
#print axioms FH.C8.split
