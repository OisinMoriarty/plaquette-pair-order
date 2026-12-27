/-
Repeated time cuts along the sweep of the marked slabs. A two-interval
estimate with one fixed loss gives the full product, with at most two
losses for each marked slab, whatever the period is.
-/
import FH.P84R_Split2
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (ZT Fld)
variable {M : Finset ℕ} {a b : ℕ} {es us : List ℕ} {V : ℕ → ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    {φ μ : ℕ → ℝ≥0∞}

theorem Sweep.bound (s : Sweep M a b es us) (h : a < b) (one : 1 ≤ c)
    (cut : ∀ i j k, a ≤ i → i < j → j < k → k ≤ b → V i k ≤ c*(V i j*V j k))
    (free : ∀ i u, a ≤ i → 1 ≤ u → i+u ≤ b → FreeSpan M i (i+u) → V i (i+u) ≤ φ u)
    (mark : ∀ j ∈ M, j < b → V j (j+1) ≤ μ j) :
    V a b ≤ c^(2*es.length) * ((us.map φ).prod * (es.map μ).prod) := by
  induction s with
  | @done a b l f =>
    have e : a+(b-a) = b := by omega
    have z := free a (b-a) le_rfl (by omega) e.le (by rw [e]; exact f)
    rw [e] at z
    simpa [pushHeight,show b-a ≠ 0 by omega] using z
  | @mark a j b es us l m f t ih =>
    have jb : j < b := by have := t.total; omega
    have tail : V j b ≤ c^(2*es.length+1) * ((us.map φ).prod * (μ j*(es.map μ).prod)) := by
      rcases Nat.lt_or_ge (j+1) b with q|q
      · have r := ih q (fun i k n x => cut i k n (by omega)) (fun i u x => free i u (by omega)) mark
        calc
          _ ≤ c*(V j (j+1)*V (j+1) b) := cut _ _ _ l (by omega) q le_rfl
          _ ≤ c*(μ j*(c^(2*es.length) * ((us.map φ).prod * (es.map μ).prod))) := by
            gcongr
            exact mark j m jb
          _ = _ := by ring
      have e : b = j+1 := by omega
      have k := t.total
      have es0 : es = [] := List.length_eq_zero_iff.mp (by omega)
      have us0 : us = [] := by
        rcases us with _|⟨u,us⟩
        · rfl
        have := t.valid u List.mem_cons_self
        simp only [List.sum_cons] at k
        omega
      subst e es0 us0
      have z := mark j m jb
      simpa using z.trans (le_mul_of_one_le_left' one)
    rcases Nat.eq_or_lt_of_le l with e|q
    · subst e
      refine tail.trans ?_
      simp only [pushHeight,Nat.sub_self,if_true,List.length_cons,List.map_cons,List.prod_cons]
      exact mul_le_mul_right' (pow_le_pow_right₀ one (by omega)) _
    have e : a+(j-a) = j := by omega
    have z := free a (j-a) le_rfl (by omega) (by omega) (by rw [e]; exact f)
    rw [e] at z
    calc
      _ ≤ c*(V a j*V j b) := cut _ _ _ le_rfl q jb le_rfl
      _ ≤ c*(φ (j-a)*(c^(2*es.length+1) * ((us.map φ).prod * (μ j*(es.map μ).prod)))) := by gcongr
      _ = _ := by
        simp only [pushHeight,show j-a ≠ 0 by omega,if_false,List.length_cons,List.map_cons,
          List.prod_cons]
        ring

theorem expW_pow (s : ℝ) (n : ℕ) : expW s^n = expW (n*s) := by
  induction n with
  | zero => simp [expW_zero]
  | succ n ih => rw [pow_succ,ih,expW_add]; congr 1; push_cast; ring

theorem expW_list (us : List ℕ) (f : ℕ → ℝ) (s : ℝ) :
    (us.map fun u => expW (f u+s)).prod = expW ((us.map f).sum + us.length*s) := by
  induction us with
  | nil => simp [expW_zero]
  | cons u us ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,ih,expW_add]
    congr 1; push_cast; ring

/-- Slab integrals over the intervals between multiples of L, counted from
the opened time origin. V includes the charges of the edges. -/
structure Stage.Layers {q : World} {ℓ : ℕ} (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)
    (δ C₃ : ℝ) (G : FHG.Graph) (V : ℕ → ℕ → ℝ≥0∞) : Prop where
  charge : ∀ i, q.Λ ≤ (G.edge i).charge
  valid : ∀ Q, FHG.Anchor.Inner q.L q.J Q → FHGR.U.GraphOk Q G
  opened : expW (-(q.Λ*a.G.E)) *
      ZT q.P 0 Fld.zero q.Φ q.L q.J a.G (P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R)) ≤
    expW (C₃*(q.L:ℝ)^2) * V 0 (q.J/q.L)
  cut : ∀ i j k, i < j → j < k → k ≤ q.J/q.L → V i k ≤ expW (C₃*(q.L:ℝ)^2)*(V i j*V j k)
  free : ∀ i u, 1 ≤ u → i+u ≤ q.J/q.L → FreeSpan (p.marks δ) i (i+u) →
    V i (i+u) ≤ expW (q.free (u*q.L) + C₃*(q.L:ℝ)^2)
  mark : ∀ j ∈ p.marks δ, V j (j+1) ≤ expW (C₃*(q.L:ℝ)^2) * a.block p δ G j

theorem Stage.Layers.splits {q : World} {ℓ : ℕ} {a : Stage q}
    {p : Pick q.P q.L q.J ℓ q.ρ a.R} {δ C₃ : ℝ} {G : FHG.Graph} {V : ℕ → ℕ → ℝ≥0∞}
    (h : a.Layers p δ C₃ G V) (v : Schedule p δ) (hf : 1 ≤ a.f) (d : 0 < δ) (e : δ < 1)
    (h₃ : 0 ≤ C₃) : a.Splits p δ v (6*C₃) G := by
  have n1 : 1 ≤ v.es.length := by
    obtain ⟨i,hi⟩ : p.indices.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro z
      have k := p.many_indices
      rw [z] at k
      change 1 ≤ a.R.length at hf
      rw [Finset.card_empty,mul_zero] at k
      omega
    exact List.length_pos_of_mem (List.mem_toFinset.mp (v.selected d e hi))
  have pos : 0 < q.J/q.L := by have := v.path.total; omega
  let s : ℝ := C₃*(q.L:ℝ)^2
  have s0 : 0 ≤ s := by positivity
  have main := v.path.bound (V:=V) (c:=expW s) (φ:=fun u => expW (q.free (u*q.L)+s))
    (μ:=fun j => expW s*a.block p δ G j) pos
    (by rw [← expW_zero]; exact expW_le s0)
    (fun i j k _ x y z => h.cut i j k x y z) (fun i u _ x y z => h.free i u x y z)
    (fun j m _ => h.mark j m)
  refine ⟨h.charge,h.valid,(h.opened.trans (mul_le_mul_left' main _)).trans ?_⟩
  have blocks : (v.es.map fun j => expW s*a.block p δ G j).prod =
      expW (v.es.length*s) * ∏ j ∈ p.marks δ, a.block p δ G j := by
    rw [List.prod_map_mul,← v.marks,List.prod_toFinset _ v.path.distinct]
    congr 1
    rw [List.map_const',List.prod_replicate,expW_pow]
  have fr : (v.us.map fun u => q.free (u*q.L)) = v.free.map q.free := by
    unfold Schedule.free heights
    rw [List.map_map]; rfl
  rw [blocks,expW_list v.us (fun u => q.free (u*q.L)) s,expW_pow,fr]
  change expW s * _ ≤ _
  calc
    _ = expW (s+(((2*v.es.length:ℕ):ℝ)*s+((v.free.map q.free).sum+v.us.length*s+v.es.length*s))) *
        ∏ j ∈ p.marks δ, a.block p δ G j := by
      simp only [← expW_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_right' (expW_le ?_) _
      have l : (v.us.length:ℝ) ≤ v.es.length+1 := by exact_mod_cast v.path.short
      have o : (1:ℝ) ≤ v.es.length := by exact_mod_cast n1
      have t := mul_le_mul_of_nonneg_right l s0
      have r := mul_le_mul_of_nonneg_right o s0
      push_cast
      change _ ≤ 6*C₃*v.es.length*(q.L:ℝ)^2 + _
      have g : 6*C₃*v.es.length*(q.L:ℝ)^2 = 6*(v.es.length*s) := by unfold s; ring
      rw [g]
      linarith

#print axioms Sweep.bound
#print axioms Stage.Layers.splits
end FH.P84R
