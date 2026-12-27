/-
FH.BP_Moment. The screened failure estimate before choosing the scale. Only the low-cost histories require a statement about admissions.
-/
import FH.BP_Kernel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {b : Fin 3 → ℝ} {l q g M A r₀ Λ : ℝ} {L : List ℝ}
    {rk : RankRule} {lam : Record} {Φ : MPot} {ext : ExtM} {G : Graph} {H : ℝ≥0∞}
    {Fl : List Flag} {f : FreeList → ℝ≥0∞}

def path (P : Params) (Q : Box) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM)
    (lam : Record) (G : Graph) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  weight P g b (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev

def Light (P : Params) (Q : Box) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM)
    (lam : Record) (G : Graph) (q A : ℝ) (L : List ℝ) (f : FreeList → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n →
    (∀ i, ts i ∉ L) → path P Q g b Φ ext lam G ts ev ≠ 0 →
    nFull Q G + bill q Q.t0 L ts ≤ A → f ⟨n,ts,ev⟩ ≤ E (-A)

def priced (rk : RankRule) (P : Params) (H : ℝ≥0∞) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (f : FreeList → ℝ≥0∞) (fl : FreeList) :=
  (Fl.map fun F => F.prob rk P H ⟨Q,lam,G,fl,false⟩).prod * f fl

theorem priced_le (rk : RankRule) (P : Params) (H : ℝ≥0∞) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (f : FreeList → ℝ≥0∞) (fl : FreeList) :
    priced rk P H Q lam G Fl f fl ≤ f fl := by
  apply mul_le_of_le_one_left'
  exact BR.prod_le_one' Fl (fun F => prob_le_oneF _ _ _ F _)

theorem light_dom (hf : ∀ fl, f fl ≤ 1) (a : Light P Q g b Φ ext lam G q A L f)
    (rk : RankRule) (H : ℝ≥0∞) (Fl : List Flag) :
    Dominated P Q g b (PhiOnM Φ Q ext G.marks) lam.wlo lam.whi (presG Q lam G)
      (priced rk P H Q lam G Fl f) q (nFull Q G-A) L := by
  intro n ts ev hs hn hw
  refine (priced_le rk P H Q lam G Fl f _).trans ?_
  have c := (Nat.cast_nonneg (nFull Q G) : 0 ≤ (nFull Q G:ℝ))
  have d := (Nat.cast_nonneg n : (0:ℝ) ≤ n).trans (bill_ge q Q.t0 L ts)
  rcases le_total ((nFull Q G:ℝ)+bill q Q.t0 L ts) A with h|h
  · exact (a n ts ev hs hn hw h).trans (E_le (by linarith))
  refine (hf _).trans ?_
  rw [← E_zero]
  exact E_le (by linarith)

theorem weighted (hw : Window M P) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : n3 b ≤ 1)
    (hp : U.PotOkM P.ε₀ Φ) (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) (hG : FH.GraphOk Q G) (hΛ : 26 ≤ Λ)
    (dl : Q.s ^ (-P.δ) ≤ 1) (ch : ∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge)
    (r1 : 1 ≤ r₀) (flags : FlagsOk P r₀ Q.s Q Fl) (length : 1 ≤ Q.len)
    (hf : ∀ fl, f fl ≤ 1) (a : Light P Q g b Φ ext lam G q A L f)
    (rk : RankRule) (H : ℝ≥0∞) :
    Zw rk P g b Φ ext Q lam G H Fl f ≤
      E ((1 + massC P.τ M)*Q.vol + l*Q.len+1-A) := by
  have k := kernel_le hw hg hg1 hb (phi_boundF hp hw.nn length ext G.marks)
    hq hl small large (light_dom hf a rk H Fl)
  unfold Zw ZG
  rw [← mul_assoc]
  refine (mul_le_mul' (fee_le hG hb hΛ dl ch r1 flags hg hg1) k).trans ?_
  rw [← E_add]
  exact E_le (le_of_eq (by ring))

#print axioms weighted
end FH.BP
