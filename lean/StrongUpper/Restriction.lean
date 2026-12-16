import StrongUpper.Readback

/-! Strictly earlier presentations are all supported below the
current timestamp. Their full values agree with the protected
answers even if the same order type has many presentations. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
variable {A : Arena B} {I E J₀ L : B.R} {h g p : B.O} {i₀ j₀ : B.N}
variable {H : Channel B} {t₀ : Stage B} {z₀ : B.R}

theorem tick {p : B.O} (h : Shows A I E p) : ∃ t : Stage B, stamp t=p :=
  ⟨HeadClock.asOrd B.H p h.ordinal,rfl⟩

theorem restricted (A : Arena B) (H : Channel B) (J L : B.R) (z : B.R) :
    prefixAt A H J L z ↔ accepted A H z ∧
      ∃ I E, Strong.Earlier A I E J L ∧ ∃ x, Strong.address A I E x=z := by
  constructor
  · rintro ⟨I,E,x,t,y,e,k,g⟩
    exact ⟨⟨I,E,x,t,y,e,trivial,g⟩,I,E,⟨y.1,k⟩,x,e⟩
  rintro ⟨⟨I,E,x,t,y,e,_,g⟩,J',L',⟨_,k⟩,z',s⟩
  obtain ⟨rfl,rfl,rfl⟩ := Strong.inject A (e.trans s.symm)
  exact ⟨I,E,x,t,y,e,k,g⟩

theorem previous (a : Shows A J₀ L (stamp t₀)) :
    prefixAt A (earlier H t₀) J₀ L=prefixAt A H J₀ L := by
  funext z
  apply propext
  constructor
  · rintro ⟨I,E,x,p,y,e,k,_,g⟩
    exact ⟨I,E,x,p,y,e,k,g⟩
  rintro ⟨I,E,x,p,y,e,k,g⟩
  obtain ⟨t,rfl⟩ := tick y
  exact ⟨I,E,x,stamp t,y,e,k,⟨t,_,rfl,y.strict a k⟩,g⟩

theorem bit_read (A : Arena B) (H : Channel B) (I E x : B.R) :
    accepted A H (Strong.address A I E x) ↔
      ∃ t : Stage B, Shows A I E (stamp t) ∧ H (key t (payload I E x)) := by
  constructor
  · rintro ⟨J,L,y,p,h,e,_,s⟩
    obtain ⟨rfl,rfl,rfl⟩ := Strong.inject A e
    obtain ⟨t,rfl⟩ := tick h
    exact ⟨t,h,s⟩
  rintro ⟨t,h,s⟩
  exact ⟨I,E,x,stamp t,h,rfl,trivial,s⟩

#print axioms previous
#print axioms bit_read
end
end GapStudy.GapNext.StrongUpper
