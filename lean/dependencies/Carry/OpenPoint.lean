import Carry.OpenMove
import OneYTruth.BareGap.Arithmetic

/-! Strict history up to (n+1) full old blocks and ω further levels.
Only the union object is required at this limit. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}

open OneY.PairPTO.Calibration Check Levels
open Endpoint.OpenBand (OmegaCut omega_of_loose)
variable {n : ℕ} {φ : Formula} {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def chartOnce (n : ℕ) : Formula :=
  .ex 17 (.ex 19 (.ex 23 (.ex 29
    (.and (tag 5 17) (.and (tag 3 19) (.and (tag 7 29) (.and (numeral (n+1) 23)
      (.ex 0 (.ex 1 (.ex 2 (.and initialChart (.and strict
        (.ex 5 (.ex 6 (atRow 17 19 5 6)))))))))))))))

theorem orig_strict : TestExtension.Original strict := by
  have u : TestExtension.Original (rows Truth.checks) :=
    (TestExtension.history Truth.checks).2.2.2.1
  simp [strict,strictClean,strictTotal,joined,ordSet,transSet,Formula.all,Formula.imp,iffF,
    TestExtension.Original,bel,Levels.triple,TestExtension.atRow,TestExtension.pair,u]

def once (n : ℕ) : Set Formula := {p | Base p ∨ p=chartOnce n}

theorem original_once (l : φ ∈ once n) : TestExtension.Original φ := by
  rcases l with h|rfl
  · exact h.original
  simp [chartOnce,tag,TestExtension.Original,TestExtension.numeral,original_chart,orig_strict,
    TestExtension.atRow]

theorem once_pure (l : φ ∈ once n) : φ.firstOrder := by
  rcases l with h|rfl
  · exact h.first
  simp [chartOnce,tag,firstOrder,numeral_first,chart_first,strict_first,atRow_first]

theorem chartOnce_real (H : HeadData V) :
    (chartOnce n).Real V D σ ζ ↔ OmegaCut H n := by
  simp (disch := decide) only [chartOnce,Real,tag,numeral_real,chart_real,strict_real,
    atRow_real,update_self,update_of_ne]
  constructor
  · rintro ⟨a,A,i,w,h,v,m,k,c,g,b,s,r,t⟩
    obtain rfl := (H.nameHeight _).mp h
    obtain rfl := (H.nameA _).mp v
    obtain rfl := (H.nameOmega _).mp m
    have p : Pos H i H.omega c := ⟨num_old H k,omega_below H,s⟩
    exact ⟨⟨c,g,b,r,t,(Endpoint.OpenBand.after p k).2⟩,i,k,p⟩
  rintro ⟨B,i,k,v⟩
  exact ⟨_,_,_,_,(H.nameHeight _).mpr rfl,(H.nameA _).mpr rfl,(H.nameOmega _).mpr rfl,
    k,B.c,B.g,B.last,v.cert,B.run,B.anc⟩

theorem once_models [Nonempty U] (n : ℕ) :
    (∀ p ∈ once n, Valid V (fun _ => True) p) ↔ ∃ M : Ground V, OmegaCut M.toHeadData n := by
  constructor
  · intro h
    obtain ⟨M⟩ := base_iff.mp (fun p b => h p (.inl b))
    exact ⟨M,(chartOnce_real M.toHeadData).mp (h _ (.inr rfl) (fun _ => M.omega)
      (fun _ _ => False) (fun _ => trivial))⟩
  rintro ⟨M,g⟩ p (b|rfl)
  · exact base_iff.mpr ⟨M⟩ _ b
  exact fun _ _ _ => (chartOnce_real M.toHeadData).mpr g

theorem once_iff (n : ℕ) (Q : Declared.Order) :
    proves (once n) Q ↔ ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Ground V),
      OmegaCut M.toHeadData n → Holds M.toHeadData Q := by
  rw [proof_iff (fun _ h => once_pure h)]
  constructor
  · intro pr U W M g
    letI : Nonempty U := ⟨M.omega⟩
    exact (valid_wo _ _).mp (pr W ((once_models _).mpr ⟨M,g⟩))
  intro h U _ W m
  obtain ⟨M,g⟩ := (once_models _).mp m
  exact (valid_wo M.toHeadData _).mpr (h M g)

theorem once_le (n : ℕ) : pto (once n) ≤ pto (loose n) := by
  apply pto_le
  intro Q p
  apply otp_le (Q:=Q)
  exact (loose_iff_holds n Q).mpr fun M g =>
    (once_iff _ _).mp p M (omega_of_loose M.toHeadData g)

#print axioms chartOnce_real
#print axioms once_le

end OmegaY.PTO.Gap.Thin.Bare.Reglue
