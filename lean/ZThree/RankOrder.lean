import ZThree.FunctionTransport

/-! Internal lexicographic order on pairs of objects. The
well-foundedness proof uses only two bounded projections of a
candidate counterexample set. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {R S : Obj D → Obj D → Prop} {a b c d i j k l : Obj D}

def Lex (R S : Obj D → Obj D → Prop) (x y : Obj D) :=
  ∃ i, before i x ∧ ∃ j, before j x ∧ x=pair i j ∧
  ∃ k, before k y ∧ ∃ l, before l y ∧ y=pair k l ∧
    (R i k ∨ i=k ∧ S j l)

theorem lex_pair (R S : Obj D → Obj D → Prop) :
    Lex R S (pair i j) (pair k l) ↔ R i k ∨ i=k ∧ S j l := by
  constructor
  · rintro ⟨_,_,_,_,e,_,_,_,_,f,p⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    obtain ⟨rfl,rfl⟩ := pair_injective f
    exact p
  exact fun p => ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,
    _,(before_pair _ _).1,_,(before_pair _ _).2,rfl,p⟩

theorem lex_test (p : LocalRelation W R) (q : LocalRelation W S) :
    LocalRelation W (Lex R S) := by
  intro X τ x y h k
  refine Plain.existsPart true h ?_
  intro Y υ π m i a
  refine Plain.existsPart true (m.pull h) ?_
  intro Z κ ρ n j b
  let t := m.trans n
  have y' := t.pull k
  refine (Plain.pair (t.pull h) (n.pull a) b).and (Plain.existsPart true y' ?_)
  intro I ξ σ r u c
  refine Plain.existsPart true (r.pull y') ?_
  intro U φ δ v z d
  let g := r.trans v
  have x' := (n.trans g).pull a
  have u' := v.pull c
  exact (Plain.pair (g.pull y') u' d).and
    ((p x' u').or ((Plain.eq x' u').and (q (g.pull b) d)))

omit [Adequate D] in
theorem Well.min {P : Obj D → Prop} (h : Well W a R) (p : Slice W a P) (e : ∃ x, mem x a ∧ P x) :
    ∃ x, mem x a ∧ P x ∧ ∀ y, mem y a → R y x → ¬ P y := by
  obtain ⟨b,u,k⟩ := p
  obtain ⟨x,m,l⟩ := e
  obtain ⟨y,q,t,v⟩ := h b u ⟨x,m,(k _).mpr ⟨m,l⟩⟩
  exact ⟨_,q,((k _).mp t).2,fun _ a b c => v _ a b ((k _).mpr ⟨a,c⟩)⟩

theorem Well.lex (p : Well W a R) (q : Well W b S) (u : W.has a) (v : W.has b) :
    Well W (product a b) (Lex R S) := by
  rintro c w ⟨z,h,m⟩
  obtain ⟨x,y,l,t,rfl⟩ := (mem_product _ _ _).mp h
  let F := fun i => ∃ j, mem j b ∧ At c i j
  have d : Predicate W F := by
    intro X τ i k
    refine exMember (Mark.const v) ?_
    intro Y υ π n j r
    exact (Mark.const w).entry (n.mark k) r
  obtain ⟨i,g,⟨z,a',f⟩,h⟩ := p.min (d.sep u) ⟨_,l,y,t,m⟩
  have e : Predicate W (At c i) := fun k => (Mark.const w).entry (Mark.const (Scope.down u g)) k
  obtain ⟨j,s,n,r⟩ := q.min (e.sep v) ⟨_,a',f⟩
  refine ⟨_,(pair_mem_product _ _ _ _).mpr ⟨g,s⟩,n,?_⟩
  intro k a' p' m'
  obtain ⟨x,y,l,t,rfl⟩ := (mem_product _ _ _).mp a'
  rcases (lex_pair _ _).mp p' with b|⟨rfl,b⟩
  · exact h _ l b ⟨_,t,m'⟩
  exact r _ t b m'

abbrev Earlier (x y : Obj D) := Lex mem mem x y

noncomputable def Clock (b : Obj D) := product (adj b b) (omegaObj D)

theorem clock_well (n : Numerical W) (h : W.has b) : Well W (Clock b) Earlier :=
  (well_mem (Scope.adj h h)).lex (well_mem n.omega) (Scope.adj h h) n.omega

theorem earlier_test (W : Scope D) : LocalRelation W Earlier :=
  lex_test (fun _ _ _ _ x y => Plain.mem x y) (fun _ _ _ _ x y => Plain.mem x y)

theorem mem_clock : mem (pair i j) (Clock b) ↔ (mem i b ∨ i=b) ∧ Here j :=
  (pair_mem_product _ _ _ _).trans (and_congr (mem_adj _ _ _) Iff.rfl)

#print axioms clock_well
end GapStudy.ThreeSort.Local.Obj
