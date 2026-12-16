import ZThree.LabRuleset

/-! A failure witness with a specified starting challenge. The
old part of the trace is kept only below the given index. -/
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

variable {S : Space D} {n m k : M.N} {f : Obj D}
noncomputable section

def stamp (n : M.N) (d : Obj D) (k : M.N) (u g h f : Obj D) :=
  traceCode D n (enter g n d) (enter h n (pair (natObj D k) u)) f

@[simp] theorem stamp_depth : depth (stamp n d k u g h f)=n := depth_code _
@[simp] theorem stamp_state : state (stamp n d k u g h f) n=d := by
  rw [state,stamp,states_code,entered]
@[simp] theorem stamp_block : block (stamp n d k u g h f) n=k := by
  rw [block,stamp,events_code,entered,sheet,fst_pair,digit_num]
@[simp] theorem stamp_supplier : supplier (stamp n d k u g h f) n=u := by
  rw [supplier,stamp,events_code,entered,snd_pair]
@[simp] theorem stamp_calls : calls (stamp n d k u g h f)=f := calls_code _
theorem stamp_encoded : Encoded (stamp n d k u g h f) := encoded_code _

theorem stamp_in (l : Limit S) (o : counts D < S)
    (p : Inside S d) (y : Inside S u) (a : Inside S g) (b : Inside S h) (c : Inside S f) :
    Inside S (stamp n d k u g h f) :=
  trace_in l o _ (enter_in l o a p _)
    (enter_in l o b (in_pair l ((nat_inside D _).up o.1) y) _) c

theorem invoice_in (l : Limit S) (o : counts D < S) (p : Inside S f) (q : Inside S u) :
    Inside S (invoice t f d k u) := by
  unfold invoice
  split
  · exact in_adj l p (in_pair l ((nat_inside D _).up o.1) q)
  exact p

include t in
theorem stamp_facts (j : mem (natObj D m) (natObj D n)) :
    state (stamp n d k u (states w) (events w) f) m=state w m ∧
    block (stamp n d k u (states w) (events w) f) m=block w m ∧
    supplier (stamp n d k u (states w) (events w) f) m=supplier w m := by
  simp only [state,block,supplier,stamp,states_code,events_code]
  have l := (num_lt (D:=D) t m n).mp j
  have e := earlier_entry t l (events w) (pair (natObj D k) u)
  exact ⟨earlier_entry t l _ _,congrArg sheet e,congrArg sndOf e⟩

end
#print axioms stamp_in
#print axioms stamp_facts
end GapStudy.ThreeSort.Local.Obj.Lab
