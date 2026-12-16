import YNext.GameEarlier

/-! From a run at the top to a run at a smaller owner. Every small
challenge lifts. Returned marks all lie in the inverse domain, so
a lower response is obtained without choosing a least supplier. -/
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


variable (a₀ : Game T R)
  (earlier : ∀ V, V<U → Vertical R δ V) (bound : U.owner≤δ.val)

include a₀ earlier bound

theorem rising_call (p : Fits U s) (q : Linked (rise δ) m s d) (c : Call R s k g) :
    ∃ h, Linked (rise δ) m g h ∧ Call R d k h := by
  have u := p.2.1 _ c.1.1.cut
  have y := (Moment.owner_le u.le).trans bound
  obtain ⟨h,w⟩ := Under.present (a₀.fits c.2) y
  exact ⟨h,w,q.offer w c.1,by rw [q.tags _ c.1.1.cut];exact (earlier _ u y _ _ w).mp c.2⟩

theorem descend (q : Linked (rise δ) m s d) (h₀ : R ((rise δ).shiftTime U) d) : R U s := by
  obtain ⟨w,z⟩ := (a₀.read _ _).mp h₀
  have y := rise_ready (U:=U) |>.mpr bound
  have p : Fits U s :=
    ⟨q.rev.lawful z.1,by simpa only [y.back] using q.rev.under z.1 y.next w⟩
  let X := fun s => Fits U s ∧ ∃ d, Linked (rise δ) m s d ∧ Clear T R d
  have x : Internal X := by
    apply a₀.internal
    intro Y Γ u h e
    unfold X
    game_form
  refine a₀.prove x ⟨p,_,q,z⟩ p ?_ ?_
  · rintro s ⟨_,d,c,r⟩
    rw [Good,←c.same];exact r.good
  rintro s ⟨p,d,q,b⟩ k g c
  obtain ⟨h,t,u⟩ := rising_call a₀ earlier bound p q c
  obtain ⟨l,z,r⟩ := b.play u
  obtain ⟨f,w,e⟩ := q.rev.transfer t.rev z
  exact ⟨f,w,⟨w.legal,w.deadline p.1 p.2⟩,l,e.rev,r⟩

#print axioms descend
end
end YNext.Inside.Language
