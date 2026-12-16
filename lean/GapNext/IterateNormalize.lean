import GapNext.IterateExact

/-! Normalize marker symbols on any open segment while retaining all local histories, the clocks witnessing their indices and the exhaustion axiom. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling


namespace Outer

variable {n : ℕ}
theorem numbers (q : Check.NatAt V n a) : Check.NatAt (Clean.rel V) n a := by
  induction n generalizing a with
  | zero => exact q
  | succ n ih =>
    obtain ⟨x,h,e⟩ := q
    exact ⟨x,ih h,e⟩

theorem copied (H : HeadData V) (l : Runs V a b c) : Runs (Clean.rel V) a b c :=
  (Truth.history_absolute (Clean.head H) H (Function.Embedding.refl U)
    (fun _ _ => Iff.rfl) (fun _ x _ => ⟨x,rfl⟩) rfl a b c).mpr l

theorem open_normal (H : HeadData V) (s : NoBound H n) : NoBound (Clean.head H) n := by
  intro i l q m
  obtain ⟨t,g,d,⟨R,v,u,y,k,b,r,p,a,e,j,h,o,w⟩,h',x⟩ := s _ l q m
  exact ⟨_,_,_,⟨R,v,u,y,k,b,numbers r,p,a,e,j,h,o,w⟩,copied H h',x⟩

theorem closed_normal (H : HeadData V) (s : Exhaust H a) : Exhaust (Clean.head H) a := by
  intro x
  obtain ⟨q,c,g,d,s,r,p⟩ := s x
  exact ⟨q,c,g,d,⟨s.left,s.right,s.cert⟩,copied H r,p⟩

theorem rules (S : Chain V (n+1)) : Tables.Satisfies (Clean.rel S.rel) (list n) := by
  letI : Nonempty S.Obj := ⟨S.om⟩
  have s : NoBound S.core (n+1+2) :=
    (Syntax.open_valid S.ground _).mp (S.counter.1 _ (.inr rfl))
  apply filled
  rintro p (rfl|h)
  · exact (Syntax.cover_valid (Clean.head S.core) (numbers S.index)).mpr
      (closed_normal S.core S.exhaust)
  exact (loose_models _).mpr ⟨Clean.ground S.ground,open_normal _ s⟩ _ h

#print axioms rules
end Outer
end GapStudy.GapNext.Iterate
