import ZThree.ArithmeticGraphs

/-!
An alphabet built from *all* reals obtained in the first pass.
Existence and canonicity of its relative well-order use only level
one. Closure under pairing follows by bounded separation over the
interpreted numerical domain.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {x y : M.R} {u v : Obj D}

theorem trace_number (D : Basis M) [Adequate D] (i : M.N) :
    domainReal D (D.B.numeral i) := by
  let a := natObj D i
  refine ⟨dbl a a,?_,?_⟩
  · intro z m
    obtain rfl := or_self_iff.mp ((mem_dbl _ _ _).mp m)
    exact nat_mem _ _
  intro n
  rw [mem_dbl,or_self,D.B.numeral_mem]
  exact (nat_inj D).eq_iff

def slot (u : Obj D) (i : M.N) (z : Obj D) :=
  ∃ y, mem y u ∧ pack (natObj D i) y z

theorem slot_def (u : Obj D) (i : M.N) : Predicate .all (slot u i) := by
  intro X τ z h
  refine exMember (constant u) ?_
  intro Y υ π m y v
  exact pack_def (num_all D) (constant _) v (m.mark h)

theorem slot_eq (p : Traces x u) (i n : M.N) :
    slot u i (natObj D n) ↔ ∃ j, D.B.pack i j=n ∧ M.lower j x := by
  constructor
  · rintro ⟨y,m,l⟩
    obtain ⟨j,rfl⟩ := (numbers _).mp (p.1 _ m)
    exact ⟨j,(pack_eq _ _ _ _).mp l,(p.2 _).mp m⟩
  rintro ⟨j,l,m⟩
  exact ⟨_,(p.2 _).mpr m,(pack_eq _ _ _ _).mpr l⟩

theorem trace_pair (p : domainReal D x) (q : domainReal D y) :
    domainReal D (D.B.pair x y) := by
  obtain ⟨u,a⟩ := p
  obtain ⟨v,b⟩ := q
  have d : Predicate .all (fun z => slot u D.B.zero z ∨ slot v D.B.one z) :=
    fun t => (slot_def _ _ t).or (slot_def _ _ t)
  obtain ⟨w,_,e⟩ := d.sep (a:=omegaObj D) trivial
  refine ⟨w,fun _ h => ((e _).mp h).1,fun i => (e _).trans ?_⟩
  simp only [and_iff_right (nat_mem _ _),slot_eq a,slot_eq b]
  exact (D.B.read x y i).symm

def second (D : Basis M) [Adequate D] : Alphabet M :=
  ⟨D.B.toGround,domainReal D,earlierReal D,⟨real_wf D,real_total,earlier_def D⟩,
    domain_def D,trace_number D,trace_pair⟩

theorem alphabet_order (D : Basis M) [Adequate D] :
    Linear M (second D).C (second D).earlier := domain_order D

#print axioms trace_pair
#print axioms second
end GapStudy.ThreeSort.Local.Obj
