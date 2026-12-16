import ZThree.LabOrder

/-! The canonical graph algebra is available in the object
language. All input and output domains of the displayed
relation can be bounded before testing a candidate for equality.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

open Branch
variable {u w g h : Obj D} {R : Obj D → Obj D → Prop}

theorem bare_iff (g : Obj D) :
    Bare g ↔ ∀ j, mem j g → j=pair (fstOf j) (sndOf j) := by
  constructor
  · intro p j h
    obtain ⟨a,b,rfl⟩ := p j h
    rw [fst_pair,snd_pair]
  exact fun e _ h => ⟨_,_,e _ h⟩

theorem cert_Bare (p : Datum H τ x) :
    Ground H τ (fun u => Bare (x u)) := by
  simp only [bare_iff]
  lab_form

theorem test_graph (p : exactGraph R g)
    (d : ∀ ⦃i j⦄, R i j → before i u ∧ before j w) :
    g=h ↔ (∀ z, mem z h → z=pair (fstOf z) (sndOf z)) ∧
      (∀ i, before i h → ∀ j, before j h → At h i j → R i j) ∧
      ∀ i, before i u → ∀ j, before j w → R i j → At h i j := by
  rw [←bare_iff]
  constructor
  · rintro rfl
    exact ⟨p.1,fun _ _ _ _ => (p.2 _ _).mp,fun _ _ _ _ => (p.2 _ _).mpr⟩
  rintro ⟨b,r,q⟩
  exact p.unique ⟨b,fun _ _ =>
    ⟨fun e => r _ e.bounds.1 _ e.bounds.2 e,fun e => q _ (d e).1 _ (d e).2 e⟩⟩

theorem check_trim (u g h : Obj D) :
    trim u g=h ↔ (∀ z, mem z h → z=pair (fstOf z) (sndOf z)) ∧
      (∀ i, before i h → ∀ j, before j h → At h i j → before i u ∧ At g i j) ∧
      ∀ i, before i g → ∀ j, before j g → before i u ∧ At g i j → At h i j :=
  test_graph (trimmed _ _) fun _ _ d => d.2.bounds

theorem check_prune (u g h : Obj D) :
    prune u g=h ↔ (∀ z, mem z h → z=pair (fstOf z) (sndOf z)) ∧
      (∀ i, before i h → ∀ j, before j h → At h i j → before j u ∧ At g i j) ∧
      ∀ i, before i g → ∀ j, before j g → before j u ∧ At g i j → At h i j :=
  test_graph (pruned _ _) fun _ _ d => d.2.bounds

theorem cert_trim (p : Datum H τ x) (q : Datum H τ y) :
    Datum H τ (fun z => trim (x z) (y z)) := by
  refine Datum.from_graph (fun _ m => trim_mem (p.owned _ m) (q.owned _ m))
    (fun l k _ m => trim_inside l (p.bound l k _ m) (q.bound l k _ m)) ?_
  simp only [check_trim]
  lab_form

theorem cert_prune (p : Datum H τ x) (q : Datum H τ y) :
    Datum H τ (fun z => prune (x z) (y z)) := by
  refine Datum.from_graph (fun _ m => prune_mem (p.owned _ m) (q.owned _ m))
    (fun l k _ m => prune_inside l (p.bound l k _ m) (q.bound l k _ m)) ?_
  simp only [check_prune]
  lab_form

#print axioms cert_trim

theorem check_chain (a g h : Obj D) :
    Branch.chain a g=h ↔ (∀ z, mem z h → z=pair (fstOf z) (sndOf z)) ∧
      (∀ i, before i h → ∀ j, before j h → At h i j →
        ∃ y, before y a ∧ At a i y ∧ At g y j) ∧
      ∀ i, before i a → ∀ j, before j g →
        (∃ y, before y a ∧ At a i y ∧ At g y j) → At h i j := by
  refine test_graph (R:=fun i j => ∃ y, before y a ∧ At a i y ∧ At g y j) ?_
    (fun _ _ ⟨_,_,h,k⟩ => ⟨h.bounds.1,k.bounds.2⟩)
  exact ⟨(chained _ _).1,fun _ _ => at_chain.trans (exists_congr fun _ =>
    (and_iff_right_of_imp fun w => w.1.bounds.2).symm)⟩

theorem cert_chain (p : Datum H τ x) (q : Datum H τ y) :
    Datum H τ (fun z => Branch.chain (x z) (y z)) := by
  refine Datum.from_graph (fun _ m => chain_mem (p.owned _ m) (q.owned _ m))
    (fun l k _ m => chain_inside l (p.bound l k _ m) (q.bound l k _ m)) ?_
  simp only [check_chain]
  lab_form

theorem cert_Held (p : Datum H τ x) (q : Datum H τ y) (s : Datum H τ z) :
    Ground H τ (fun u => Held (x u) (y u) (z u)) :=
  (s.before q).and (cert_ListedAt p q)

theorem limited_iff (g h : Obj D) : Limited g h ↔
    ∀ i, before i h → ∀ j, before j h → At h i j → before j g :=
  ⟨fun e _ _ _ _ k => e k,fun d _ _ k => d _ k.bounds.1 _ k.bounds.2 k⟩

theorem cert_Limited (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => Limited (x z) (y z)) := by
  simp only [limited_iff]
  lab_form

#print axioms cert_chain
end GapStudy.ThreeSort.Local.Obj.Lab
