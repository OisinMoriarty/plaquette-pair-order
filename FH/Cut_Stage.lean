/-
At stage zero both energy comparisons are unconditional, including unsupported
exteriors. The empty graph is represented for every cube.
-/
import FH.Cut_Apply
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)
variable {U : List Timed} {f : FHG.FreeList → ℝ≥0∞} {φ : History → ℝ} {H : Hs d → ℝ≥0∞}
open FH.HX.Sh
open FH.R6.CN (Data Realized)
open FH.RiskH.Prim (Zplain)
variable {s : Data} {k : ℕ}
variable {Γ : FHG.Graph} {ξ : FHG.ExtM} {C L : ℝ}
variable {A : HB d J → ℝ≥0∞} {Fl : List FHG.Flag}

theorem zero_energy (s : Data) (hor : Bool) (V : CbB d J)
    (G : Finset (MkB d J)) (ω : HB d J) : energy s 0 hor V G ω = 0 := by
  have hz : (Pot.zero (s.M d J hor)).on (cls' V.1) 0 ω G = 0 := by
    haveI : IsEmpty (Pot.zero (s.M d J hor)).ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty
  exact congrArg Complex.re hz

theorem zero_ordinary (s : Data) (Q : Box) (lam : Record) (l : List Timed) :
    ordinary s 0 Q .open_ lam l = 0 := by
  have h : s.Φ 0 = 0 := by
    funext X h m
    exact FH.R6.prefB_zero ..
  simp [ordinary,h,FHG.PhiOnM]

theorem zero_above (s : Data) (hor : Bool) (V : CbB d J) (G : Finset (MkB d J))
    (e : ExB d J) (Γ : FHG.Graph) : Above s 0 hor V G e Γ .open_ 0 := by
  intro n ts ev w σ ht he hσ ha hk
  rw [zero_energy,zero_ordinary]
  positivity

theorem zero_below (s : Data) (hor : Bool) (V : CbB d J) (e : ExB d J) :
    Below s 0 hor V e .open_ 0 := by
  intro n ts ev w σ ht he hσ ha hk
  rw [zero_energy,zero_ordinary,add_zero]

omit [NeZero J] in
theorem empty_presents (V : CbB d J) : Presents V ∅ FHG.Graph.empty := by
  refine ⟨?_,?_,?_,?_,fun e => Fin.elim0 e,fun v => Fin.elim0 v⟩
  · simp [Units,units,FHG.Graph.empty,unB]
  · simp [FHG.nSrc,FHG.Graph.empty,srcs]
  · exact Nat.zero_le _
  · constructor
    all_goals intro a; exact Fin.elim0 a

theorem zero_fixed (hv : s.Valid) (hp : s.Period 0 d J)
    (lc : s.LC 0) (hΛ : 0 ≤ s.q.Λ) (hC : s.q.Λ + 2 ≤ s.c.Ccl) (hc : s.c.ccl ≤ 1)
    (hl : s.R 0 ≤ V.1.s) (hr : V.1.s ≤ 2 * s.R 0) (h : adC s.P s.g V.1 e)
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) (hi : Interior V.1 G)
    (hu : Presents V G Γ)
    (hL : 0 ≤ L) (hA : Measurable A) (hf : Fits s V.1 Fl L)
    (ht : Covers V G e A (prob s V.1 (rcB V.1 e) Γ Fl)) :
    (∫⁻ ω : HB d J, A ω ∂kerC s.P s.g V.1 G e) ≤
      kerC s.P s.g V.1 ∅ e Set.univ * unitPrice s G L := by
  have hz := c12_fixed hv (fun _ h' => False.elim (Nat.not_lt_zero _ h')) hp lc hΛ hC hc hl hr h
    hs hG hi hu (ξ:=.open_) trivial (zero_above s hor V G e Γ) (zero_below s hor V e) hL hA hf ht
  simpa only [dens,zero_energy,Real.exp_zero,er,ENNReal.ofReal_one,one_mul,lintegral_one] using hz

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.empty_presents
#print axioms FH.RiskH.Marked.zero_fixed

