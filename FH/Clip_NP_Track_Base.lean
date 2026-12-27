/-
Lift the full analytic disc to the ordinary chart prefix. Unlike the
zero-field estimates used to close C13, the threshold here comes after
the choice of Clow and we use the original c.cs.
-/
import FH.Clip_NP_Inset_Bridge
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Track
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k i : ℕ} {hor : Bool}

def Bound (c : Cst) (C₅ Cr R₀ : ℝ) : Prop :=
    ∀ (P : PM) (mG : MeasurableSpace (ML P)) (Ki : P.Cb → P.Hist → ℕ) (g : ℝ) (agree) (F₀ : Fam P g) (ok : Finset P.Cell → ML P → Prop) (i : ℕ), Mod6 P mG Ki ok g agree c C₅ R₀ → OkC ok →
      In5 mG agree c (c.lam R₀ 0) Cr F₀ → (∀ a, LokS ok (F₀.lab a)) → 200 * c.Rj R₀ i ≤ P.per →
      (∀ k ≤ i, LCrS P ok g (c.Rj R₀ k) (stage c R₀ F₀ k).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
      ∀ k ≤ i + 1, CN.Pre5 mG ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2

abbrev low (s : Data) : Cst := {s.c with Clow := s.A+1}

def Prior (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ) : Prop :=
  CN.Pre5 (M:=model s.g d J s.P hor) (mGB d J) (Spn (M:=s.M d J hor) (s.initial d J hor))
    (agrees (s.M d J hor) (chosen s.g d J) agB) s.c s.q.R₀ k
    (pot (chosen s.g d J) (s.S d J hor k).1) (fam (chosen s.g d J) (s.S d J hor k).2)

structure Tower (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (i : ℕ) : Prop where
  hc : s.c.Ok
  h1 : 1 ≤ s.q.R₀
  base : s.Base d J hor
  hp : 200 * s.R i ≤ (s.M d J hor).per
  pre : ∀ k ≤ i+1, Prior s d J hor k

theorem Tower.view (u : Tower s d J hor i) (hk : k ≤ i+1) :
    Inset.Reads (chosen s.g d J) agB (s.S d J hor k).1 (s.S d J hor k).2 := by
  induction k with
  | zero => exact ⟨fun a => a.elim,fun j => Inset.from_ok _ (u.base.2.ok j)⟩
  | succ k ih =>
    have h : k ≤ i := by omega
    have p : Inset.Context (M:=s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) agB
        s.c c5 s.q.R₀ (chosen s.g d J) k (s.S d J hor k).1 (s.S d J hor k).2 := by
      refine ⟨u.base.1,(cover _ _ _ _ _).mod u.base.1 (localK _ _ hor false),
        Inset.localizer _ _ _ false,u.pre _ (by omega),u.hc,u.h1,?_,ih (by omega)⟩
      exact le_trans (mul_le_mul_of_nonneg_left (Rj_mon u.hc u.h1 h) (by norm_num)) u.hp
    exact p.next

def LC (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (i : ℕ) : Prop :=
  ∀ k ≤ i, LCrS (model s.g d J s.P hor) (Spn (M:=s.M d J hor) (s.initial d J hor)) s.g (s.R k)
    (pot (chosen s.g d J) (s.S d J hor k).1) s.c.r₀ s.c.K s.c.Ccl s.c.ccl (s.A+1)

theorem start (hc : s.c.Ok) (hR : 1 ≤ s.q.R₀)
    (pre : Bound (low s) c5 14 s.q.R₀)
    (b : s.Base d J hor) (hp : 200 * s.R i ≤ (s.M d J hor).per)
    (lk : LC s d J hor i) : Tower s d J hor i := by
  have h := cover s.g d J s.P hor
  have mo := h.mod (b.1.lw (s.A+1)) (localK _ _ hor false)
  have ok := okc (chosen s.g d J) (spn_ok _ (fun j => (b.2.ok j).conn.1))
  have u := pre _ _ _ _ _ _ _ i mo ok (in5 _ (b.2.lw (s.A+1)))
    (fun j => lok _ (FH.CN.spn_lokS _ b.2.flag j)) hp
    (fun j hj => by rw [stage_low,h.stage]; exact lk j hj)
  refine ⟨hc,hR,b,hp,fun k hk => ?_⟩
  have v := u k hk
  rw [stage_low,h.stage] at v
  exact ⟨v.lab,v.pot,v.c17,v.B,v.okm⟩

end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.start
#print axioms FH.RiskH.NP.Track.Tower.view
