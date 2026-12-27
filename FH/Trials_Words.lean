/-
The word at each open temporal cut agrees with the Marked ordinary history.
The incoming word at the upper face is a left limit, and this is why the
no-event part of Typical is needed.
-/
import FH.Trials_Typical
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
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}
variable {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)}

theorem read_time (h : adC s.P s.g V.1 e) (hG : Interior V.1 G)
    (hU : Units V.1 G (units V.1 Γ)) (ht : ts ∈ Ti V.1 J n)
    (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n))
    {t : ℝ} (hl : V.1.t0 < t) (hu : t < V.1.t1) (hm : md J t ≠ 0)
    {x : Site} (hx : x ∈ V.1.sites) :
    FHG.MHist.word ⟨V.1,rcB V.1 e,Γ,fl V.1 J ts ev σ,false⟩ t x =
      vl (filled V G e ev w ts) (tp d x) (md J t) := by
  have hp : md J t ∈ Set.Ioo 0 (J:ℝ) :=
    ⟨lt_of_le_of_ne (md_pos t).1 hm.symm,(md_pos t).2⟩
  have ha := clock_md (cb_len V) ⟨hl,hu⟩ hp
  have hi : inT V.1 J (md J t) := (clock_iff (cb_len V) hp).mpr (ha.symm ▸ ⟨hl,hu⟩)
  have he := Marked.word h hG hU ht hf hc hx hk σ hp.1 hp.2 hi
  rw [ha] at he
  simp only [FHG.MHist.word,FHG.MHist.pres,Bool.false_eq_true,if_false,Marked.pres_eq]
  exact he

theorem words (h : adC s.P s.g V.1 e) (hG : Interior V.1 G)
    (hU : Units V.1 G (units V.1 Γ)) (ht : ts ∈ Ti V.1 J n)
    (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n))
    (hn : Nest V.1 Q) (hp : Periodic d J z j) (hy : Typical Q J (filled V G e ev w ts)) :
    let l := readIn s V e Γ (fl V.1 J ts ev σ) Q
    let B := shift z j Q
    let m := rcB B (extC B (filled V G e ev w ts) G)
    same Q z l.wlo m.wlo ∧ same Q z l.whi m.whi := by
  dsimp only
  obtain ⟨a,b,c⟩ := hn.ends
  have inS' (x : Site) (hx : x ∈ Q.sites) := (hn.spatial hp (hn.sub hx)).mpr hx
  constructor
  · intro x hx
    rw [lo _ ((Translate.site _).mpr hx),hp.spatial]
    simp only [extC,if_pos (inS' x hx)]
    change vl _ _ (md J (Q.t0 + j)) = _
    rw [hp.reduce]
    exact (read_time h hG hU ht hf hc hk σ a (b.trans c) hy.1 (hn.sub hx)).symm
  · intro x hx
    rw [hi _ ((Translate.site _).mpr hx),hp.spatial]
    simp only [extC,if_pos (inS' x hx)]
    rw [t1_add,mdR_eq (by rw [hp.reduce];exact hy.2.1),hp.reduce]
    have hi := read_time h hG hU ht hf hc hk σ (a.trans b) c hy.2.1 (hn.sub hx)
    refine Eq.trans ?_ hi.symm
    exact (vl_pre le_rfl (fun i h₁ h₂ => (hy.2.2 i (le_antisymm h₁ h₂)).elim)).symm
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.words

