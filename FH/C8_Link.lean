/-
Assemble the exact record-indexed conclusion of X.Core_shell17 using the pointwise shell construction at any admissible pair of crossing halves.
-/
import FH.C8_Wrap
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
variable {Q Q' Qc : Box} {S : State} {e : Ext} {lam : Record}
  {d : CoreDatum} {ts : Fin d.n → ℝ} {z : Site} {j : ℤ}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)} {x y L : ℝ}

theorem mass_same {d' : CoreDatum} {t : Fin d'.n → ℝ} (h : d.rcd ts = d'.rcd t) :
    mass S Qc d ts = mass S Qc d' t := by
  have n := congrArg (fun r : Record => r.acts.length) h
  simp only [CoreDatum.rcd,List.length_ofFn] at n
  rw [mass,mass,h,n]

def emptyFill : Fill :=
  ⟨0,Set.univ,0,Fin.elim0,Fin.elim0,Fin.elim0,0,Fin.elim0,Fin.elim0,0,Fin.elim0,Fin.elim0,
    Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩

def Filled (S : State) (e : Ext) (Q Qc : Box) (lam : Record)
    (Good : Record → Prop) (Goal : Fill → Prop) (L : ℝ) : Prop :=
  ∃ (F : Record → Fill) (Z : Record → ℝ≥0∞),
    (∀ r, Good r → Goal (F r) ∧ FillGlue S (F r) L (Z r)) ∧
    ∀ (Fs : Finset ℕ) (dat : ℕ → CoreDatum) (G : ∀ i, Set (Fin (dat i).n → ℝ)),
      (∀ i ∈ Fs, ∀ i' ∈ Fs, dat i = dat i' → i = i') →
      (∀ i ∈ Fs, (dat i).Ok Qc ∧ MeasurableSet (G i) ∧
        ∀ ts ∈ G i, StrictMono ts ∧ Good ((dat i).rcd ts)) →
      ∀ x y : ℝ, (∀ i ∈ Fs, ∀ ts ∈ G i, lower x (Z ((dat i).rcd ts))) →
        lower y (∑ i ∈ Fs, ∫⁻ ts in G i, mass S Qc (dat i) ts) →
        lower (y + x - L) (Zfree S 0 e Q lam)

theorem link (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ)
    (e1 : Even z.1) (e2 : Even z.2) (h : Tr z j Qc Q')
    (ht : Q.t0 ≤ Q'.t0) (hu : Q'.t1 ≤ Q.t1) (hl : wordLoss Q' ≤ L)
    (Good : Record → Prop) (Goal : Fill → Prop)
    (hg : ∀ r, Good r → WellFormed Qc r ∧ ∀ a ∈ r.acts, a.kind = .half)
    (plan : ∀ (d : CoreDatum) (ts : Fin d.n → ℝ), Hops Qc d → Good (d.rcd ts) →
      ∃ (f : Fill) (Y : ℝ≥0∞), Goal f ∧ FillGlue S f L Y ∧
        (d.Ok Qc → StrictMono ts → extra S e Q Q' lam (plus z d) (plusT j ts) Y)) :
    Filled S e Q Qc lam Good Goal L := by
  classical
  have aux : ∀ r, ∃ (f : Fill) (Y : ℝ≥0∞), Good r → Goal f ∧ FillGlue S f L Y ∧
      ∀ (d : CoreDatum) (ts : Fin d.n → ℝ), d.Ok Qc → StrictMono ts → d.rcd ts = r →
        Y * mass S Qc d ts ≤ price S e Q Q' lam z j d ts := by
    intro r
    by_cases hr : Good r
    swap; · exact ⟨emptyFill,0,fun h' => absurd h' hr⟩
    obtain ⟨a,t,ha,ea,hm⟩ := choose_all (price S e Q Q' lam z j) (hg r hr).1 (hg r hr).2
    obtain ⟨f,Y,hf,hh,hz⟩ := plan a t ha (ea.symm ▸ hr)
    refine ⟨f,Y,fun _ => ⟨hf,hh,?_⟩⟩
    intro d ts hd hts ed
    obtain ⟨h1,h2,h3⟩ := hm d ts hd hts ed
    have key := hz h1 h2
    rw [extra,plus_mass hP e1 e2 h,mass_same (ea.trans ed.symm)] at key
    exact key.trans h3
  choose f Y hf using aux
  refine ⟨f,Y,fun r hr => ⟨(hf r hr).1,(hf r hr).2.1⟩,?_⟩
  intro Fs dat G hin hd x y hx hy
  refine shifted_glue hP hM e1 e2 h ht hu hl hin ?_ hy
  intro i hi
  obtain ⟨d0,m,hg'⟩ := hd i hi
  refine ⟨d0,m,?_⟩
  intro t hG
  obtain ⟨mono,good⟩ := hg' t hG
  exact ⟨mono,(hg _ good).1,(mul_le_mul_right' (of_lower (hx i hi t hG)) _).trans
    ((hf _ good).2.2 _ t d0 mono rfl)⟩
end FH.C8
#print axioms FH.C8.link
