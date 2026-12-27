/-
  Flag probabilities are invariant within a retained reserve, including random sides and arbitrary phase laws.
-/
import FH.SH_MTrial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

variable {P : Params} {H : ℝ≥0∞} {rk : RankRule} {u v : ι → Word} {F : Flag}

open Classical in
def chance (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag)
    (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev) : ℝ≥0∞ :=
  let p := F.avg fun T => if Admitted P H T (trialRec rk Q lam G ℓ T) then 1 else 0
  let m := ⌈TT P H F.r ^ 2⌉₊
  match F.mode with
  | .half => if p < 1 / 2 then 1 else 0
  | .trials => (1 - p) ^ m
  | .both => if p < 1 / 2 then 1 else (1 - p) ^ m

theorem chance_eq (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag)
    (Q : Box) {lam : Record} (hp : plain lam)
    (G : Graph) {n : ℕ} (s : Fin n → ℝ) (e : Fin n → FreeEvent) :
    chance rk P H F Q lam G (lst s e) = F.prob rk P H ⟨Q,lam,G,⟨n,s,e⟩,false⟩ := by
  have he : trialRec rk Q lam G (lst s e) =
      candRec rk ⟨Q,lam,G,⟨n,s,e⟩,false⟩ := funext (trialRec_eq rk Q hp G s e)
  unfold chance Flag.prob Flag.padm
  rw [he]
  cases F.mode <;> rfl

theorem chance_le (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag)
    (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev) :
    chance rk P H F Q lam G ℓ ≤ 1 := by
  unfold chance
  cases F.mode <;> dsimp only <;> try split_ifs
  all_goals first | exact le_rfl | exact zero_le _ | exact pow_le_one₀ (zero_le _) (tsub_le_self)

theorem avg_eq {Q : Box} (hr : 256 ≤ F.r) (hd : Q.deep F.x (16*F.r))
    {f g : Box → ℝ≥0∞} (h : ∀ T, Nest Q T → f T = g T) : F.avg f = F.avg g := by
  have he (ph) (w) (hw : w ∈ Set.Icc F.r (2*F.r)) :
      placeE (1/8) w (fun v => f (cand ph F.x w v)) =
      placeE (1/8) w (fun v => g (cand ph F.x w v)) := by
    unfold placeE
    exact congrArg (_ * ·) (setLIntegral_congr_fun
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun _ hv => h _ (trial hr hd ph hw hv))
  unfold Flag.avg
  refine tsum_congr fun ph => ?_
  split_ifs
  · exact congrArg (_ * ·) (congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Icc (he ph)))
  · rw [he ph _ ⟨le_rfl,by linarith⟩]

theorem Paths.chance_eq (p : Paths I B Q lam G L ℓ u v) (i : ι) (hi : i ∈ I)
    (hr : 256 ≤ F.r) (hd : (B i).deep F.x (16*F.r))
    (rk : RankRule) (P : Params) (H : ℝ≥0∞) :
    chance rk P H F (B i) (recP (B i) lam L (u i) (v i)) G (part (B i) ℓ) =
      chance rk P H F Q lam G ℓ := by
  classical
  have e := avg_eq hr hd
    (f := fun T => if Admitted P H T
      (trialRec rk (B i) (recP (B i) lam L (u i) (v i)) G (part (B i) ℓ) T) then 1 else 0)
    (g := fun T => if Admitted P H T (trialRec rk Q lam G ℓ T) then 1 else 0)
    (fun T h => by dsimp only; rw [p.trial i hi h rk P H])
  unfold chance
  rw [e]

#print axioms chance_eq
#print axioms chance_le
#print axioms Paths.chance_eq
end FH.QG.SH.MF
