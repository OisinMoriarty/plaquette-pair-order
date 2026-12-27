/-
From individual lifted walls to the product of ordinary flags. Keep a single
chosen convention per flag all the way through the power.
-/
import FH.Trials_Clear
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}

def flags (y : Fin n → V3) (ρ : Fin n → ℝ) (ψ : Fin n → Cv8 → Phase) (v : Fin n → Cv8) :=
  List.ofFn fun i => unitFlag (y i) (ρ i) (ψ i (v i))

def total (ρ : Fin n → ℝ) := ∑ i, ρ i ^ (3 / 2 : ℝ)

structure Allowed (s : Data) (Q : Box) (y : Fin n → V3) (ρ : Fin n → ℝ) : Prop where
  size : ∀ i, s.q.r₀ ≤ ρ i ∧ ρ i ≤ Q.s / s.P.K
  inside : ∀ i, FHG.Q3 (y i) (16 * ρ i) ⊆ Q.gset
  disj : ∀ i j, i ≠ j → Disjoint (FHG.Q3 (y i) (16 * ρ i)) (FHG.Q3 (y j) (16 * ρ j))
  deep : ∀ i, Q.gdeep (y i) (Q.s / 6)

theorem fits {Q : Box} (hQ : 0 ≤ Q.s) (h : Allowed s Q y ρ) (ψ : Fin n → Cv8 → Phase) (v : Fin n → Cv8) :
    Fits s Q (flags y ρ ψ v) (total ρ) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact h.size i
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact h.inside i
  · exact List.pairwise_ofFn.mpr fun i j hij => h.disj i j hij.ne
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact ⟨le_rfl,by change 0 ≤ (1:ℝ)+Q.s ^ _; positivity⟩
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact flag_law _ _ _
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact h.deep i
  · rw [flags,List.map_ofFn,List.sum_ofFn]
    exact le_rfl

def readIn (s : Data) (V : CbB d J) (e : ExB d J) (Γ : FHG.Graph) (l : FHG.FreeList) :=
  FHG.candRec s.rk ⟨V.1,rcB V.1 e,Γ,l,false⟩

def Transfer (s : Data) (V : CbB d J) (e : ExB d J) (G : Finset (MkB d J)) (Γ : FHG.Graph)
    (x y : Fin n → V3) (ρ : Fin n → ℝ) (ψ : Fin n → Cv8 → Phase) : Prop :=
  ∀ m (ts : Fin m → ℝ) (ev : Fin m → Ev0 V.1) w (σ : Equiv.Perm (Fin m)),
    ts ∈ Ti V.1 J m → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
    ∀ ha : Can J (filled V G e ev w ts), Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
    ∀ i v, Walls (x i) (y i) (ρ i) v (ψ i v) s.P s.g (readIn s V e Γ (fl V.1 J ts ev σ)) G ⟨_,ha⟩

theorem covers (hv : s.Valid) (hper : s.Period k d J) (hor : Bool)
    (hr : ∀ i, 3000 ≤ ρ i) (hp : ∀ i, 200 * ρ i ≤ min (d:ℝ) J)
    (hs : ∀ i, Separated G (x i) (ρ i)) (hw : Transfer s V e G Γ x y ρ ψ) (v : Fin n → Cv8) :
    Covers V G e (missAll (s.M d J hor) s.g x ρ G v)
      (prob s V.1 (rcB V.1 e) Γ (flags y ρ ψ v)) := by
  intro m ts ev w σ ht he hσ ha hk
  rw [prob,flags,List.map_ofFn,List.prod_ofFn]
  exact Finset.prod_le_prod' fun i _ =>
    one_bound hv hper hor (hr i) (hp i) (hs i) (hw m ts ev w σ ht he hσ ha hk i (v i))

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.covers

