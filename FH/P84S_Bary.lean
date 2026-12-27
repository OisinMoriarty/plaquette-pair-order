/-
Within the chosen window, every possible barycentric reference cell
gives the ordinary mean. This resolves both the arbitrary choice and
the antipodal ambiguity.
-/
import FH.P84S_Frame
open FH.PA FH.PB
noncomputable section
namespace FH.P84S

variable {n : ℕ} {α : Type} {S : Finset α}
def avg (S : Finset α) (f : α → ℝ) := (∑ z ∈ S, f z) / S.card

theorem avg_band (hs : S.Nonempty) {f : α → ℝ} (hf : ∀ z ∈ S, Band n (f z)) :
    Band n (avg S f) := by
  have h : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  unfold Band avg
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · have k := Finset.sum_le_sum (s:=S) (fun z hz => (hf z hz).1)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (n/8:ℝ)] using k
  · have k := Finset.sum_le_sum (s:=S) (fun z hz => (hf z hz).2)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (3*n/8:ℝ)] using k

theorem avg_cdf [NeZero n] (hs : S.Nonempty) {f : α → ℝ} (hf : ∀ z ∈ S, Band n (f z))
    {p : ℝ} (hp : Band n p) :
    p + (∑ z ∈ S, cdf n (f z - p)) / S.card = avg S f := by
  have h : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [Finset.sum_congr rfl (fun z hz => (hf z hz).close hp),Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,avg]
  field_simp
  ring

theorem Sign.avg_image [DecidableEq α] {e : α → α} (he : Function.Injective e)
    (σ : Sign) (hs : S.Nonempty) (f : α → ℝ) (hv : ∀ x ∈ S, f (e x) = σ.real (f x)) :
    avg (S.image e) f = σ.real (avg S f) := by
  have h : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  unfold avg
  rw [Finset.sum_image he.injOn,Finset.card_image_of_injective S he,Finset.sum_congr rfl hv]
  cases σ with
  | keep => rfl
  | turn k =>
    simp only [real,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp

variable [NeZero n] {T : Finset (RC n n)}
def mean (S : Finset (RC n n)) : Triple :=
  (avg S (fun x => (pos x).1),avg S (fun x => (pos x).2.1),avg S (fun x => (pos x).2.2))

theorem bary_mean (hs : T.Nonempty) (hf : ∀ z ∈ T, Central n (pos z)) :
    baryC T = mean T ∧ Central n (baryC T) := by
  have e : baryC T = mean T := by
    rw [baryC,dif_pos hs]
    exact Prod.ext (avg_cdf (f:=fun x => (pos x).1) hs (fun z hz => (hf z hz).1)
      (hf _ hs.choose_spec).1)
      (Prod.ext (avg_cdf (f:=fun x => (pos x).2.1) hs (fun z hz => (hf z hz).2.1)
        (hf _ hs.choose_spec).2.1)
        (avg_cdf (f:=fun x => (pos x).2.2) hs (fun z hz => (hf z hz).2.2)
          (hf _ hs.choose_spec).2.2))
  refine ⟨e,?_⟩
  rw [e]
  exact ⟨avg_band hs (fun z hz => (hf z hz).1),avg_band hs (fun z hz => (hf z hz).2.1),
    avg_band hs (fun z hz => (hf z hz).2.2)⟩

namespace Motion
variable (m : Motion)

theorem bary (s : T ⊆ m.frame n) (hne : T.Nonempty) :
    m.AR n (baryC T) (baryC (T.image m.rc)) := by
  have f := fun z hz => m.mem_frame.mp (s (show z ∈ T from hz))
  obtain ⟨e₁,a⟩ := bary_mean hne (fun z hz => (f _ hz).2.1)
  obtain ⟨e₂,b⟩ := bary_mean (hne.image m.rc) (by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact (f _ hu).2.2)
  refine ⟨?_,a,b⟩
  rw [e₁,e₂]
  exact Prod.ext
    (m.x.avg_image m.inj_rc hne (fun z => (pos z).1)
      (fun z hz => congrArg Prod.fst (f z hz).1))
    (Prod.ext (m.y.avg_image m.inj_rc hne (fun z => (pos z).2.1)
      (fun z hz => congrArg (fun w => w.2.1) (f z hz).1))
      (m.t.avg_image m.inj_rc hne (fun z => (pos z).2.2)
        (fun z hz => congrArg (fun w => w.2.2) (f z hz).1)))

end Motion
end FH.P84S
#print axioms FH.P84S.avg_band
#print axioms FH.P84S.avg_cdf
#print axioms FH.P84S.bary_mean
#print axioms FH.P84S.Motion.bary
