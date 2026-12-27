/-
The induction retains only locality on arbitrary histories. All analytic
estimates used below hold on the measurable history subtype alone.
-/
import FH.Clip_NP_Inset_Size
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6
open FH.R5 (TC TCl Ok5)
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.RiskH.NP.Part FH.RiskH.Part Classical
variable {k j : ℕ} {U : Pot M} {F : Fam M g} {L : Label M g}

def ULocal (S : Set M.Hist) (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (U : Pot M) : Prop :=
  ∀ i (ω ν : M.Hist), ν ∈ S → agree (U.sup i) ω ν →
    ∀ G y, U.val i ω G y = U.val i ν G y

def LLocal (S : Set M.Hist) (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (L : Label M g) : Prop :=
  ∃ t : L.Θ₀ → Prop, (∀ᵐ θ ∂L.π₀, t θ) ∧ ∀ θ, t θ → ∀ f : L.Smp,
    (∀ i, TCl (L.x i) (L.r i) (f i)) →
      ∀ (ω ν : M.Hist), ν ∈ S → agree L.S ω ν →
        ∀ G y, L.f ω G θ f y = L.f ν G θ f y

theorem from_ok {κ δ : ℝ} (S : Set M.Hist) (a : Ok5 mG agree κ δ L) :
    LLocal S agree L := by
  obtain ⟨t,ht,_,ha⟩ := a.gd
  exact ⟨t,ht,fun θ h f hf ω ν _ e G y => (ha θ h f hf).1 (ω,G) (ν,G) y ⟨e,rfl⟩⟩

def Reads (S : Set M.Hist) (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (U : Pot M) (F : Fam M g) : Prop :=
  ULocal S agree U ∧ ∀ i, LLocal S agree (F.lab i)

structure Context {M : PM} {g : ℝ} (mG : MeasurableSpace (ML M))
    (Ki : M.Cb → M.Hist → ℕ) (ok : Finset M.Cell → ML M → Prop)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (c : Cst) (C₅ R₀ : ℝ) (S : Set M.Hist) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  raw : Mod6 M mG Ki ok g agree c C₅ R₀
  kept : Mod6 (Part.keep M S) mG (moves M S Ki) ok g (agrees M S agree) c C₅ R₀
  trim : Localizer M g S agree
  pre : CN.Pre5 (M:=Part.keep M S) mG ok (agrees M S agree) c R₀ j (pot S U) (fam S F)
  hc : c.Ok
  h1 : 1 ≤ R₀
  hp : 200 * c.Rj R₀ j ≤ M.per
  ih : Reads S agree U F
variable (r : Context mG Ki ok agree c C₅ R₀ S j U F)
include r
local notation "RR" => c.Rj R₀ j
local notation "WW" => (2 ^ j : ℕ)

theorem Context.sml {i : F.ι} (hi : Elig WW (F.lab i)) :
    (F.lab i).S ⊆ M.B (F.lab i).anchor (RR / 20) :=
  (eligible r.kept r.hc r.h1 r.pre r.hp i hi).S

theorem Context.near {x : M.Pt} {Q : M.Cb} (hq : TC M x RR Q) (a : U.ι)
    (ha : ¬ Disjoint (U.sup a) (M.cells Q)) : U.sup a ⊆ M.B x (3 * RR) :=
  sup_in r.kept r.hc r.h1 r.pre (Q:=Q) (b:=x) ⟨hq.s1,hq.s2,hq.sub,hq.deep⟩ a ha

theorem Context.mono {X Y : Finset M.Cell} {ω ν : M.Hist} (sub : X ⊆ Y)
    (h : agree Y ω ν) : agree X ω ν := r.raw.lx.amono _ _ _ _ sub h

theorem Context.ball {x : M.Pt} {a b : ℝ} {ω ν : M.Hist} (le : a ≤ b)
    (h : agree (M.B x b) ω ν) : agree (M.B x a) ω ν :=
  r.mono (r.raw.bgeo.mono _ _ _ le) h

theorem Context.pos : 0 < RR := Rj0 r.hc r.h1 _

theorem Context.tcl (x : M.Pt) (n : ℕ) :
    IsProbabilityMeasure (M.trLaw x RR n) ∧ ∀ᵐ q ∂M.trLaw x RR n, TCl x RR q :=
  trLaw_ok r.raw _ (Rj_ge0 r.hc r.h1 j) r.hp _

theorem Context.ind (i : F.ι) {t : (F.lab i).Θ₀ → Prop}
    (h : ∀ᵐ θ ∂(F.lab i).π₀, t θ) : ∀ᵐ θ ∂(F.lab i).π, Gd (F.lab i) t θ :=
  (Gd_ae (r.pre.lab i).1 h).mono fun _ ht => ⟨ht.1,fun i => (tr S).mp (ht.2 i)⟩

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.Context.ind
