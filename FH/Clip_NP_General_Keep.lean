/-
A restricted-history model with unchanged geometry, prices, mark space,
labels, exterior records, trial laws and admission. Histories are the
original histories satisfying S, with the induced measurable space.
-/
import FH.General_Sub
import FH.Clip_Bare
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

def keep (M : PM) (S : Set M.Hist) : PM := {
  M with
  Hist := S
  hM := inferInstance
  mu := fun g G => (M.mu g G).comap Subtype.val
  w := fun y ω => M.w y ω.1
  Ko := fun X ω => M.Ko X ω.1
  pins := fun X ω => M.pins X ω.1
  ext := fun Q ω => M.ext Q ω.1
  ker := fun g Q G e => (M.ker g Q G e).comap Subtype.val
  wi := fun Q y ω => M.wi Q y ω.1
  wo := fun Q y ω => M.wo Q y ω.1
}

def pot (S : Set M.Hist) (U : Pot M) : Pot (keep M S) :=
  ⟨U.ι, U.sup, fun a ω => U.val a ω.1, U.gen⟩

def lab (S : Set M.Hist) (L : Label M g) : Label (keep M S) g :=
  ⟨L.S,L.m,L.Θ₀,L.π₀,L.marks,L.nF,L.x,L.r,fun ω => L.f ω.1,L.A⟩

def fam (S : Set M.Hist) (F : Fam M g) : Fam (keep M S) g := ⟨F.ι,fun i => lab S (F.lab i)⟩

def agrees (M : PM) (S : Set M.Hist) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) :
    Finset (keep M S).Cell → (keep M S).Hist → (keep M S).Hist → Prop :=
  fun X ω ω' => agree X ω.1 ω'.1

def moves (M : PM) (S : Set M.Hist) (Ki : M.Cb → M.Hist → ℕ) :
    (keep M S).Cb → (keep M S).Hist → ℕ := fun Q ω => Ki Q ω.1

structure Cover (M : PM) (g : ℝ) (S : Set M.Hist) (E : M.Ext → Prop) : Prop where
  ms : MeasurableSet S
  mu : ∀ G, ∀ᵐ ω ∂M.mu g G, ω ∈ S
  take : ∀ Q (ω : M.Hist) G, ω ∈ S → E (M.ext Q ω G)
  ker : ∀ Q G e, ∀ᵐ ω ∂M.ker g Q G e, ω ∈ S ↔ E e

variable {E : M.Ext → Prop} (h : Cover M g S E)
include h

theorem Cover.ker_ae {e : M.Ext} (he : E e) (Q : M.Cb) (G : ML M) :
    ∀ᵐ ω ∂M.ker g Q G e, ω ∈ S := (h.ker Q G e).mono fun _ hk => hk.mpr he

theorem Cover.ker_zero {e : M.Ext} (he : ¬ E e) (Q : M.Cb) (G : ML M) :
    (keep M S).ker g Q G e = 0 :=
  comap_zero h.ms ((h.ker Q G e).mono fun _ hk => mt hk.mp he)

theorem Cover.ker_lint {e : M.Ext} (he : E e) (Q : M.Cb) (G : ML M)
    (f : M.Hist → ℝ≥0∞) :
    ∫⁻ ω : S, f ω.1 ∂(keep M S).ker g Q G e = ∫⁻ ω, f ω ∂M.ker g Q G e :=
  lint_val h.ms (h.ker_ae he Q G) f

theorem Cover.ker_int {e : M.Ext} (he : E e) (Q : M.Cb) (G : ML M)
    (f : M.Hist → ℂ) :
    ∫ ω : S, f ω.1 ∂(keep M S).ker g Q G e = ∫ ω, f ω ∂M.ker g Q G e :=
  int_val h.ms (h.ker_ae he Q G) f

theorem Cover.zrep (U : Pot M) (F : Fam M g) (y : Fld) :
    Zrep (pot S U) (fam S F) y = Zrep U F y := by
  classical
  unfold Zrep
  apply tsum_congr
  intro n
  congr 1
  apply tsum_congr
  intro A
  split_ifs with hA hb hc
  · apply integral_congr_ae
    filter_upwards with θ
    exact int_val h.ms (h.mu _) (fun ω =>
      let G := Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1
      M.w y ω * Complex.exp (U.tot y ω G) * ∏ i, (F.lab (A i)).f ω G (θ i).1 (θ i).2 y)
  · exact (hb hA).elim
  · exact (hA hc).elim
  · rfl

end FH.RiskH.NP.Part

namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6 FH.RiskH.NP.Part FH.RiskH.Part
variable {d J : ℕ} [NeZero d] [NeZero J]

def chosen (g : ℝ) (d J : ℕ) [NeZero d] : Set (HB d J) := {ω | Fine g ω.1}
def good (g : ℝ) (e : ExB d J) : Prop := Fine g e.2.2.1

theorem cover (g : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) :
    Cover (pmC d J P hor) g (chosen g d J) (good g) := by
  exact ⟨measurable_subtype_coe (Fine.ms g),fun G => fine_law P g G,
    fun Q _ G h => Fine.ext h Q.1 G,fun Q G e => fine_iff P g Q.1 G e⟩

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.cover
#print axioms FH.RiskH.NP.Part.Cover.zrep
