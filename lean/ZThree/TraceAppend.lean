import ZThree.LabTrace

/-! Appending a new last entry to an arbitrary coded table.
The possibly ill-formed tail past its old length is removed,
so the lemmas apply to every proposed failure witness. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {S : Space D} {m n : (digits D t).N}
noncomputable section

def enter (g : Obj D) (n : M.N) (w : Obj D) :=
  adj (trim (natObj D n) g) (pair (natObj D n) w)

theorem entered (g : Obj D) (n : M.N) (w : Obj D) :
    getN (enter g n w) n=w := by
  refine val_unique ((mem_adj _ _ _).mpr (.inr rfl)) ?_
  intro z p
  rcases (mem_adj _ _ _).mp p with r|e
  · exact (irrefl _ (at_trim.mp r).1).elim
  exact (pair_injective e).2

theorem val_same {z : Obj D} (e : ∀ y, At g z y ↔ At h z y) : valOf g z=valOf h z := by
  have r (a : Obj D) : OnlyHere g (At g z) a ↔ OnlyHere h (At h z) a :=
    ⟨fun ⟨_,p,q⟩ => ⟨((e _).mp p).bounds.2,(e _).mp p,
      fun _ _ k => q _ ((e _).mpr k).bounds.2 ((e _).mpr k)⟩,
     fun ⟨_,p,q⟩ => ⟨((e _).mpr p).bounds.2,(e _).mpr p,
      fun _ _ k => q _ ((e _).mp k).bounds.2 ((e _).mp k)⟩⟩
  classical
  by_cases m : ∃ a, OnlyHere g (At g z) a
  · obtain ⟨a,t⟩ := m
    exact (picked t).trans (picked ((r _).mp t)).symm
  have k : ¬∃ a, OnlyHere h (At h z) a := fun ⟨a,t⟩ => m ⟨a,(r _).mpr t⟩
  rw [valOf,valOf,pick,pick,dif_neg m,dif_neg k]

theorem earlier_entry (l : m < n) (g u : Obj D) :
    getN (enter g n u) m=getN g m := by
  refine val_same fun y => ?_
  have q := earlier ((num_lt t m n).mpr l)
  unfold At enter
  rw [mem_adj]
  refine ⟨?_,fun h => .inl (at_trim.mpr ⟨q,h⟩)⟩
  rintro (h|h)
  · exact (at_trim.mp h).2
  exact (l.ne (nat_inj D (pair_injective h).1)).elim

theorem enter_in (l : Limit S) (o : counts D < S) (a : Inside S g) (f : Inside S w)
    (i : M.N) : Inside S (enter g i w) :=
  in_adj l (trim_inside l ((nat_inside D _).up o.1) a)
    (in_pair l ((nat_inside D _).up o.1) f)

@[simp] theorem depth_code (n : M.N) : depth (traceCode D n g h s)=n := by
  simp [depth,traceCode]
@[simp] theorem states_code (n : M.N) : states (traceCode D n g h s)=g := by
  simp [states,traceCode]
@[simp] theorem events_code (n : M.N) : events (traceCode D n g h s)=h := by
  simp [events,traceCode]
@[simp] theorem calls_code (n : M.N) : calls (traceCode D n g h s)=s := by
  simp [calls,traceCode]
theorem encoded_code (n : M.N) : Encoded (traceCode D n g h s) := by simp [Encoded]

theorem trace_in (l : Limit S) (o : counts D < S) (m : M.N)
    (a : Inside S g) (b : Inside S h) (f : Inside S w) :
    Inside S (traceCode D m g h w) :=
  in_pair l (in_pair l ((nat_inside D _).up o.1) (in_pair l a b)) f

end
#print axioms earlier_entry
#print axioms trace_in
end GapStudy.ThreeSort.Local.Obj.Lab
