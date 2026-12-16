import YNext.GameVertical

/-! Keep all forced labels of the cut, recover a witness with no
uncontrolled large parameters, and reflect it to the exact original
cut deadline. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B} {a b c : Ord B}

open Hull (Low Rich Core)


def Required (m : ℕ) (s : B.O) (k : B.N) (δ : Hull.Gate B) (g : B.O) :=
  Writes (fun i => listed s i ∧ i<P B.A k) (fun i => packet ((rise δ).shiftTime (stamp m s i))) g

theorem required (s : B.O) (k : B.N) (δ : Hull.Gate B) (m : ℕ) :
    ∃ g, Required m s k δ g := by
  have t : CanWrite (fun i => listed s i ∧ i<P B.A k)
      (fun i => packet ((rise δ).shiftTime (stamp m s i))) := by
    intro Y Γ x u a b
    inside_form
  exact t.table (k:=P B.A k) fun _ h => h.2

theorem Required.low (t : Required m s k δ g) (x : Rich δ)
    (p : ∀ i, listed s i → i<P B.A k → (stamp m s i).owner≤δ.val) : Low δ g :=
  (Writes.low x t (k:=P B.A k) (fun _ h => h.2)).mpr fun i e =>
    (ClosedRead.label x.toCore _).mpr (rise_ready.mpr (p i e.1 e.2)).next

def Fixed (δ : Hull.Gate B) (m : ℕ) (s : B.O) (k : B.N) (d : B.O) :=
  ∀ i, listed s i → i<P B.A k → stamp m d (φ B.A k i)=(rise δ).shiftTime (stamp m s i)

theorem Required.preserve (t : Required m s k δ g) :
    Restore R (plate j (packet U)) (plate k g) d ↔
      R U d ∧ sheet d=j ∧ Fixed δ m s k d := by
  simp only [Restore,snd_plate,packet_tag,Claim,sheet_plate]
  refine and_congr_right (fun _ => and_congr_right fun _ => ?_)
  constructor
  · intro h i w y
    exact packet_inj (h i _ (Writes.value t ⟨w,y⟩))
  intro h i u q
  obtain ⟨b,rfl⟩ := (Writes.read t).mp q
  exact congrArg packet (h _ b.1 b.2)

theorem ClosedRead.plate_low (x : Core δ) (i : B.N) (a : Low δ s) :
    Low δ (plate i s) := (boxed x).mpr ⟨x.num _,a⟩

namespace Locked
variable (x : Locked T R δ) (a₀ : Game T R)
include x a₀

theorem reflect (a : Lawful m s) (c : listed s (P B.A k))
    (u : (stamp m s (P B.A k)).owner≤δ.val)
    (p : R ((rise δ).shiftTime (stamp m s (P B.A k))) d) (w : Fixed δ m s k d)
    (on_image : ∀ i, listed s i → i<P B.A k → listed d (φ B.A k i)) :
    ∃ g, sheet g=sheet d ∧ Keeps m s k g ∧ R (stamp m s (P B.A k)) g := by
  have b : ∀ i, listed s i → i<P B.A k → (stamp m s i).owner≤δ.val :=
    fun _ h l => (Moment.owner_le (a.strict h c l).le).trans u
  obtain ⟨z,q⟩ := required s k δ m
  have l := ClosedRead.plate_low x.rich.toCore (sheet d)
    ((ClosedRead.label x.rich.toCore _).mpr (rise_ready.mpr u).next)
  have y := ClosedRead.plate_low x.rich.toCore k (q.low x.rich b)
  obtain ⟨f,h,e⟩ := x.restore _ _ l y ⟨d,q.preserve.mpr ⟨p,rfl,w⟩⟩
  obtain ⟨t,n,j⟩ := q.preserve.mp e
  obtain ⟨g,m₀⟩ := low_present x.rich.toCore (a₀.fits t).1 h
  have r := x.smaller a₀ m₀ u t
  refine ⟨g,m₀.same.symm.trans n,?_,r⟩
  intro i v t'
  have e₀ := j i v t'
  have d₀ : listed g (φ B.A k i) := by
    rw [←m₀.domain,listed,n]
    exact on_image i v t'
  rw [m₀.tags _ d₀] at e₀
  exact ((m₀.ready _ d₀).back.symm.trans (congrArg _ e₀)).trans (rise_ready.mpr (b i v t')).back

theorem supply (a : Lawful m s) (c : Gate B.A k (sheet s))
    (v : Supply B.A k (sheet s) (sheet d)) (u : (stamp m s (P B.A k)).owner≤δ.val)
    (p : R ((rise δ).shiftTime (stamp m s (P B.A k))) d) (w : Fixed δ m s k d) :
    ∃ g, sheet g=sheet d ∧ Call R s k g := by
  obtain ⟨g,e,h,r⟩ := x.reflect a₀ a c.cut u p w (fun _ m l => (v.low.point _ m l).marked)
  exact ⟨g,e,⟨c,by rw [e];exact v,h⟩,r⟩

end Locked
#print axioms Locked.reflect
#print axioms Locked.supply
end
end YNext.Inside.Language
