import ZThree.FiniteGraphs

/-! Arithmetic graphs computed inside the numerical stage agree
with their values in the underlying arithmetic, by induction only
on realized number predicates. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function OneY.PairPTO.ACA
open OmegaY.PTO.Gap.SetTree (Term)
open Inner.Count (Evaluates)
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {X : Type} {Γ : Ctx M X} {i j : X → M.N}
    {R : Obj D → Obj D → Prop} {E : Obj D → Obj D → Obj D → Prop}
    {s t : Obj D} {op : M.N → M.N}

theorem Link.on_nats (h : Link U R) (p : Term Γ.num i) (q : Term Γ.num j) :
    Simple Γ (fun w => R (natObj D (i w)) (natObj D (j w))) := by
  obtain ⟨A,d⟩ := (h (Mark.left _) (Mark.right _)).small.cost
  obtain ⟨V,k,l⟩ := Space.common A (counts D)
  have a := (number_address D (num p)).up (Forward.fixed l)
  have b := (number_address D (num q)).up (Forward.fixed l)
  exact zero.mp (d (.const V) (.fixed k) (seen_two a b))

theorem iter_read (h : Triple .all E) (s t : Obj D) (p : Term Γ.num i) (q : Term Γ.num j) :
    Simple Γ (fun w => Iter E s t (natObj D (i w)) (natObj D (j w))) :=
  Link.on_nats (U:=.all) (R:=Iter E s t)
    (fun a b => iter_def (num_all _) h (constant _) (constant _) a b) p q

theorem exact_eval (h : Triple .all E) (q : Evaluates D.B.ar op)
    (base : t=natObj D (op D.B.zero))
    (step : ∀ i j, E s (natObj D (op i)) (natObj D j) ↔ op (D.B.succ i) = j)
    (i j : M.N) : Iter E s t (natObj D i) (natObj D j) ↔ op i=j := by
  let P := fun i => ∀ j, Iter E s t (natObj D i) (natObj D j) ↔ op i=j
  have d : Simple (numCtx M) P := by
    refine allN ?_
    intro X Γ π m j p
    have v := m.num (numId _)
    exact (iter_read h s t v p).iff (Simple.of_old (q.readable v p))
  refine (d.toDef true 0).strong D.B.ar.model (zero_iff.mpr D.B.low) ?_ i j
  intro a ih b
  constructor
  · rintro ⟨g,m,p,e⟩
    rcases p _ (nat_mem _ a) _ (nat_mem _ b) e with ⟨v,w⟩|⟨x,u,y,r,l,k,n⟩
    · obtain rfl := nat_inj D v
      exact (nat_inj D (w.trans base)).symm
    obtain ⟨c,rfl⟩ := (numbers _).mp u
    obtain ⟨v,rfl⟩ := (numbers _).mp r
    obtain rfl := (numeral_next _ _ _).mp l
    obtain rfl := (ih c (D.B.ar.lt_succ c) v).mp ⟨g,m,p,k⟩
    exact (step _ _).mp n
  rintro rfl
  rcases D.B.ar.pred a with rfl|⟨a,rfl⟩
  · have v : Here t := base.symm ▸ nat_mem _ _
    exact base ▸ (Iter.start (R:=E) (s:=s) v)
  have z := (ih a (D.B.ar.lt_succ a) _).mpr rfl
  exact z.advance (nat_mem _ _) (nat_mem _ _) (nat_mem _ _) (nat_mem _ _)
    ((numeral_next _ _ _).mpr rfl) ((step _ _).mpr rfl)

#print axioms exact_eval
end GapStudy.ThreeSort.Local.Obj
