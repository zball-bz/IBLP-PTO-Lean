import ZThree.RayBuilder

/-! A new row of the ray table may contain many outputs. Every
computation in that row still uses the preceding table, and exact
values of all earlier rows are preserved. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {n i l : (digits D t).N}

theorem Filled.read (p : Filled t d n g) (a : l < n)
    (b : Ray A (sheet d) 0 i l) :
    valOf g (addr D i l)=rayValue t d g i l :=
  Writes.value p (addr_inj (D:=D) t) (i:=(i,l)) ⟨a,b⟩

theorem Filled.next (p : Filled t d n g) (q : Arith.Moves.Route A (sheet d))
    (r : ∀ z, mem z h ↔ ∃ i, Ray A (sheet d) 0 i n ∧
      z=pair (addr D i n) (rayValue t d g i n)) :
    Filled t d (D.B.succ n) (union (dbl g h)) := by
  let E := union (dbl g h)
  have e : Writes (fun ij : (A).N × (A).N => addr D ij.1 ij.2)
      (fun ij => ij.2 < (A).raw.S n ∧ Ray A (sheet d) 0 ij.1 ij.2)
      (fun ij => rayValue t d g ij.1 ij.2) E := by
    intro z
    rw [show mem z E ↔ mem z g ∨ mem z h from subset_union,p,r]
    constructor
    · rintro (⟨⟨i,j⟩,⟨l,m⟩,v⟩|⟨i,m,v⟩)
      · exact ⟨(i,j),⟨(lt_next A j n).mpr l.le,m⟩,v⟩
      exact ⟨(i,n),⟨succ_gt n,m⟩,v⟩
    rintro ⟨⟨i,j⟩,⟨l,m⟩,v⟩
    rcases ((lt_next A j n).mp l).eq_or_lt with rfl|b
    · exact .inr ⟨i,m,v⟩
    exact .inl ⟨(i,j),⟨b,m⟩,v⟩
  refine e.same ?_
  rintro ⟨i,j⟩ ⟨k,l⟩
  have o := q.link _ l.active.1 l.active.2.1
  dsimp only at l k ⊢
  by_cases m : Arith.Moves.e A (sheet d) j=i
  · simp only [rayValue,m,if_true]
  have y := ((l.cases q).resolve_left m).2
  have x := o.pLt.trans_le ((lt_next _ _ _).mp k)
  have z := e.value (addr_inj (D:=D) t) (i:=(i,Arith.Moves.p A (sheet d) j))
    ⟨x.trans (succ_gt _),y⟩
  have b := p.read x y
  unfold rayValue
  erw [if_neg m,if_neg m,z,b]

#print axioms Filled.next
end GapStudy.ThreeSort.Local.Obj.Lab
