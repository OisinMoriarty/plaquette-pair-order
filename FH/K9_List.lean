/-
K9_List. The pieces of `C3` (H.19) as NAMED PROPOSITIONS, for the actual family
(coupA, ro3, ve3, slots (2,e)), in the form `Stat` of V84K_Wire. Statements only;
nothing is proved here. C3 is to follow from C3Int, C3Err, C3X, C3Z.
  C3Int   the discrete term is the mean of `T3`, and `T3` is integrable
  C3Err   the mean of the errors `Er1`, `Er2` tends to 0 along J | m
  C3G     the second density block `Gb` of one bin is a `Sample` (used for C3X, C3Z)
  C3X     (iii), ordinary events: the bare packet
  C3Z     (iii), corrections: `LCorr`
Proved, not listed: `split` (K9_Split: bare + (i)-(iv) + errors at one history),
the bounds for (i), (ii), (iv) and the errors (K9_Size), the bare limit
(`V84KB.bz_int`, V84K_Bare).
-/
import FH.K9_Ev
import FH.V84K_Wire

open MeasureTheory Filter FH.C Topology
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.V84S FH.V84KW

def C3Int {D : Local} : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ _ g o _ =>
  (∀ m s s' k e, Integrable (T3 b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g o (fun e => (2,e)) m s s' k e)
    (Interface.law b ε P hor L J c R₀ N)) ∧
  ∀ m, disc3 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) N g o (fun e => (2,e)) m =
    avB fun s s' => ∑ e, ∑ k, ∫ γ, T3 b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g o (fun e => (2,e)) m s s' k e γ
      ∂Interface.law b ε P hor L J c R₀ N

def C3Err {D : Local} : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ _ g o _ =>
  letI : Fintype (Lab' b ε P hor L J c R₀ N) := Fintype.ofFinite _
  Tendsto (fun m => ∫ γ, (∑ a, Er1 b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g o (fun e => (2,e)) m a γ +
    ∑ a, Er2 b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g o (fun e => (2,e)) m a γ)
      ∂Interface.law b ε P hor L J c R₀ N) (FJ J) (𝓝 0)

def C3G {D : Local} : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g _ cs =>
  ∀ᶠ m in FJ J, ∀ᵐ γ ∂Interface.law b ε P hor L J c R₀ N, ∀ s s' (k : Fin (m^2)) (e : Link L),
    J86.E.Sample B g cs.density (J86.E.nearby J) (kc J k) (kc J k) e e
      (Gb b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g (fun e => (2,e)) m s s' k e γ)

def C3X {D : Local} : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g _ cs =>
  ∀ᶠ m in FJ J, ∀ (k : Fin J) (i : Link L), ∀ᵐ γ ∂Interface.law b ε P hor L J c R₀ N,
    J86.E.Packet (J86.E.Sample B g cs.density (J86.E.nearby J) k k i i)
      (J86.E.count (path b ε P hor L J c R₀ N (FH.W14.coupA b ε hor L h₂) h₂) i k γ)
      (Xb b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g (fun e => (2,e)) m k i γ)

def C3Z {D : Local} : Stat D := fun b ε P hor L J _ _ c R₀ N h₂ B g _ cs =>
  ∀ᶠ m in FJ J, ∀ a (k : Fin J) (i : Link L), ∀ᵐ γ ∂Interface.law b ε P hor L J c R₀ N,
    J86.E.LCorr B cs.current a B g cs.density (J86.E.nearby J) k i
      (Zb b ε P hor J c R₀ N (FH.W17.ro3 b ε hor L h₂) (FH.W17.ve3 b ε hor L h₂) g (fun e => (2,e)) m a k i γ)
end FH.K9
