import YNext.TrimCall

/-! Rebuild an old sparse table after replacing a single mark.
The endpoint chosen by numerical pruning is sufficient. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


def swapEnd (s : B.O) (j : B.N) (U : Moment B (m+1)) (i : B.N) :=
  if i=j then U else stamp m s i

theorem lay (s : B.O) (j : B.N) (U : Moment B (m+1)) (p : Stem B.A i) :
    ∃ d, Framed m d ∧ sheet d=i ∧ ∀ x, listed d x → stamp m d x=swapEnd s j U x := by
  have w : CanStamp i (swapEnd s j U) := by
    intro Y Γ x u a b
    have t : Def B.H Γ (fun z => «on» B.A i (x z) ∧
        ((x z=j ∧ packet U=u z) ∨ (x z≠j ∧ packet (stamp m s (x z))=u z))) := by
      inside_form
    exact t.congr fun z => by
      simp only [comp_apply,swapEnd]
      split <;> simp_all only [ne_eq,not_false_eq_true,true_and,false_and,or_false,false_or,
        not_true_eq_false]
  obtain ⟨d,t,r,v⟩ := w.make p
  exact ⟨d,t,r,fun _ e => v _ (r ▸ e)⟩

theorem new_cut (a : Lawful m s) (p : Prune B.A (sheet s) i) (t : Normalize B.A i)
    (v : EndCase (sheet s) i (tip B.A i) (stamp m s (tip B.A i)) U) :
    ∃ d, sheet d=i ∧ Cut m s d ∧ stamp m d (tip B.A (sheet d))=U := by
  obtain ⟨d,h,r,y⟩ := lay s (tip B.A i) U (p.stem a.stem)
  have x : stamp m d (tip B.A (sheet d))=U := by
    rw [r,y _ (by unfold listed;rw [r];exact p.last),swapEnd,if_pos rfl]
  refine ⟨d,r,⟨by rw [r];exact p,by rw [r];exact t,h,?_,?_⟩,x⟩
  · intro j g e
    rw [r] at e
    exact (y j g).trans (if_neg e.ne)
  rw [x,r];exact v

theorem Cut.top (c : Cut m s d) (p : hot B.A (sheet d) (tip B.A (sheet d))) :
    ∀ i, listed d i → stamp m d i=stamp m s i := by
  intro i u
  rcases (c.prune.bounds _ u).eq_or_lt with e|e
  · rw [e];exact c.last.active p
  exact c.keep _ u e

end
end YNext.Inside.Language
