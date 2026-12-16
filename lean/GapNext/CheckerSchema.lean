import GapNext.CheckerTransfer

/-! Close the fixed list of axioms and three interface formulas under subformulas. This is a finite external list, with a single external bound on the number of variables. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


structure Task where
  rules : List Formula
  zero : Formula
  next : Formula
  fail : Formula
  typed : ∀ p ∈ rules, p.firstOrder
  initial : zero.firstOrder
  step : next.firstOrder
  last : fail.firstOrder

noncomputable def task : Task :=
  ⟨Test.fixed,Test.zero,Test.succ,Test.fail,Test.fixed_pure,Test.zero_pure,Test.succ_pure,Test.fail_pure⟩

def Child (l : List Formula) : Formula → Prop
  | .neg f | .ex _ f => f∈l
  | .and f g => f∈l ∧ g∈l
  | _ => True
def Closed (l : List Formula) := ∀ p∈l, p.firstOrder ∧ Child l p

variable {f g : Formula} {s t : List Formula}

theorem Closed.member (q : Closed s) {p : Formula} (m : p∈s) (u : ∀ f∈s, f∈t) :
    p.firstOrder ∧ Child t p := by
  have e := q p m
  refine ⟨e.1,?_⟩
  cases p <;> first | trivial | exact u _ e.2 | exact ⟨u _ e.2.1,u _ e.2.2⟩

theorem Closed.append (l : Closed s) (r : Closed t) : Closed (s++t) := by
  intro p m
  rcases List.mem_append.mp m with v|v
  · exact l.member v (fun _ h => List.mem_append_left _ h)
  exact r.member v (fun _ h => List.mem_append_right _ h)

theorem close_one (h : f.firstOrder) : ∃ s, Closed s ∧ f∈s := by
  induction f with
  | eq | rel => exact ⟨[_],by simp [Closed,Child,firstOrder],List.mem_singleton_self _⟩
  | mem | exSet => exact h.elim
  | neg p ih =>
    obtain ⟨s,e,a⟩ := ih h
    refine ⟨p.neg::s,?_,List.mem_cons_self⟩
    intro f m
    rcases List.mem_cons.mp m with rfl|r
    · exact ⟨h,List.mem_cons_of_mem _ a⟩
    exact e.member r fun _ p => List.mem_cons_of_mem _ p
  | ex i p ih =>
    obtain ⟨s,e,a⟩ := ih h
    refine ⟨p.ex i::s,?_,List.mem_cons_self⟩
    intro f m
    rcases List.mem_cons.mp m with rfl|r
    · exact ⟨h,List.mem_cons_of_mem _ a⟩
    exact e.member r fun _ p => List.mem_cons_of_mem _ p
  | and p q ih jh =>
    obtain ⟨s,e,a⟩ := ih h.1
    obtain ⟨t,b,c⟩ := jh h.2
    refine ⟨p.and q::(s++t),?_,List.mem_cons_self⟩
    intro f m
    rcases List.mem_cons.mp m with rfl|r
    · exact ⟨h,List.mem_cons_of_mem _ (List.mem_append_left _ a),
        List.mem_cons_of_mem _ (List.mem_append_right _ c)⟩
    exact (e.append b).member r fun _ p => List.mem_cons_of_mem _ p

theorem close_many (h : ∀ p ∈ s, Formula.firstOrder p) :
    ∃ t, Closed t ∧ ∀ p∈s, p∈t := by
  induction s with
  | nil => exact ⟨[],by simp [Closed],by simp⟩
  | cons p l ih =>
    obtain ⟨u,q,a⟩ := close_one (h _ List.mem_cons_self)
    obtain ⟨v,r,b⟩ := ih (fun p e => h p (List.mem_cons_of_mem _ e))
    refine ⟨u++v,q.append r,?_⟩
    intro f h
    rcases List.mem_cons.mp h with rfl|m
    · exact List.mem_append_left _ a
    exact List.mem_append_right _ (b _ m)

structure Schema extends Task where
  nodes : List Formula
  closed : Closed nodes
  rules_in : ∀ p ∈ rules, p∈nodes
  zero_in : zero∈nodes
  step_in : next∈nodes
  fail_in : fail∈nodes

noncomputable def Task.schema (A : Task) : Schema := by
  have h : ∀ p∈A.zero::A.next::A.fail::A.rules, Formula.firstOrder p := by
    simp only [List.forall_mem_cons]
    exact ⟨A.initial,A.step,A.last,A.typed⟩
  let l := close_many h
  have w := l.choose_spec.2
  have e : A.zero ∈ l.choose := w _ List.mem_cons_self
  have f : A.next ∈ l.choose := w _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have g : A.fail ∈ l.choose := w _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨A,l.choose,l.choose_spec.1,fun _ t => w _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t))),e,f,g⟩

namespace Schema
variable (C : Schema)
def id (p : Formula) := C.nodes.idxOf p
def arity := (C.nodes.toFinset.sup Formula.bound)+2

theorem inject (a : f∈C.nodes) (b : g∈C.nodes) (e : C.id f=C.id g) : f=g := by
  have p := List.getElem?_idxOf a
  unfold id at e
  rw [e,List.getElem?_idxOf b] at p
  exact (Option.some.inj p).symm

theorem short (a : f∈C.nodes) : f.bound<C.arity :=
  (Finset.le_sup (f:=Formula.bound) (List.mem_toFinset.mpr a)).trans_lt (by unfold arity;omega)
theorem free_lt (a : f∈C.nodes) (q : f.free false i) : i<C.arity :=
  (Formula.free_lt q).trans (C.short a)
end Schema

#print axioms Task.schema
end GapStudy.GapNext.Ceiling.Checker
