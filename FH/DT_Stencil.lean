/-
The exact normal difference follows from lattice conservation. Tangential differences telescope directly into long strips.
-/
import FH.DT_Strips
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Mesh
open Classical
variable {M : Type} [AddCommGroup M] [Fintype M]
variable {f g : M → ℝ} {a b c : M} {n p q j N : ℕ} {r k l u v t : ℝ}


variable {h : M → ℝ}

def smooth (a b c : M) (n : ℕ) (f : M → ℝ) := avg c n (avg b n (avg a n f))

theorem smooth_one (a b c : M) (f : M → ℝ) : smooth a b c 1 f = f := by
  simp [smooth,avg_one]
theorem smooth_ab (a b c : M) (n : ℕ) (f : M → ℝ) :
    smooth a b c n f = smooth b a c n f := by rw [smooth,smooth,avg_comm b n a]
theorem smooth_bc (a b c : M) (n : ℕ) (f : M → ℝ) :
    smooth a b c n f = smooth a c b n f := by rw [smooth,smooth,avg_comm c n b]
theorem smooth_add (a b c : M) (n : ℕ) (f g : M → ℝ) :
    smooth a b c n (f+g) = smooth a b c n f + smooth a b c n g := by
  simp only [smooth,avg,band_add,smul_add]
theorem smooth_neg (a b c : M) (n : ℕ) (f : M → ℝ) :
    smooth a b c n (-f) = -smooth a b c n f := by
  simp only [smooth,avg,band_neg,smul_neg]
theorem smooth_delta (a b c : M) (n : ℕ) (d : M) (f : M → ℝ) :
    smooth a b c n (delta d f) = delta d (smooth a b c n f) := by
  simp only [smooth,avg_delta]
theorem smooth_double (a b c : M) (n : ℕ) (f : M → ℝ) :
    smooth a b c (n+n) f = mid (n • a) (mid (n • b) (mid (n • c) (smooth a b c n f))) := by
  simp only [smooth,avg_twice,avg_mid]

theorem smooth_strip (h : Pack a b c f n u) (hn : 0 < n) (hu : 0 ≤ u)
    (hq : (q:ℝ) ≤ 2*r) (nr : (n:ℝ) ≤ r) (d : M) :
    Pay (delta d (smooth a b c n (band b n (band c q f)))) (6*r*n) (12*r*n*u) := by
  have z := (((h.strip hn hu q hq nr).avg b hn).avg c hn).delta d
  exact z.mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tangent (hf : Pack a b c f n u) (hn : 0 < n) (hu : 0 ≤ u)
    (hq : (q:ℝ) ≤ 2*r) (nr : (n:ℝ) ≤ r) (p : ℕ) :
    Pay (delta (n • b) (smooth a b c n (band b p (band c q f)))) (6*r*n) (12*r*n*u) := by
  rw [← smooth_delta,window,smooth_delta]
  exact smooth_strip hf hn hu hq nr _

def Closed (a b c : M) (f g h : M → ℝ) := delta a f = -(delta b g + delta c h)

theorem spread (hf : Closed a b c f g h) (n p q : ℕ) :
    delta (n • a) (band b p (band c q f)) =
      -(delta (p • b) (band a n (band c q g)) + delta (q • c) (band a n (band b p h))) := by
  rw [← band_delta,← band_delta,← FTC a n,hf,band_neg,band_add,band_neg,band_add,band_neg,band_add]
  congr 2
  · rw [band_comm b p c,band_comm b p a,FTC,band_delta,band_delta,band_comm c q a]
  · rw [band_comm c q a,FTC,band_delta,band_delta,band_comm b p a]

theorem normal (hd : Closed a b c f g h) (hg : Pack a b c g n u) (hh : Pack a b c h n u)
    (hn : 0 < n) (hu : 0 ≤ u) (hp : (p:ℝ) ≤ 2*r) (hq : (q:ℝ) ≤ 2*r) (nr : (n:ℝ) ≤ r) :
    Pay (delta (n • a) (smooth a b c n (band b p (band c q f)))) (12*r*n) (24*r*n*u) := by
  rw [← smooth_delta,spread hd,smooth_neg,smooth_add,smooth_delta,smooth_delta]
  have x : Pay (delta (p • b) (smooth a b c n (band a n (band c q g)))) (6*r*n) (12*r*n*u) := by
    rw [smooth_ab]
    exact smooth_strip hg.ab hn hu hq nr _
  have y : Pay (delta (q • c) (smooth a b c n (band a n (band b p h)))) (6*r*n) (12*r*n*u) := by
    rw [smooth_bc,smooth_ab]
    exact smooth_strip hh.bc.ab hn hu hp nr _
  exact (x.add y).neg.mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem terminal (hf : Pack a b c f n u) (hn : 0 < n) (hu : 0 ≤ u)
    (hp : p ≤ 4*n) (hq : q ≤ 4*n) (nr : (n:ℝ) ≤ r) :
    Pay (smooth a b c n (band b p (band c q f))) (r*n) (2*r*n*u) := by
  have z := ((hf.cap hn hp hq).avg b hn).avg c hn
  exact z.mono (by rw [sq]; gcongr) (by rw [sq,← mul_assoc]; gcongr)
end Mesh
end FH.DT
#print axioms FH.DT.Mesh.normal
#print axioms FH.DT.Mesh.tangent
#print axioms FH.DT.Mesh.terminal

