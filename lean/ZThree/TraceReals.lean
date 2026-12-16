import ZThree.NaturalAddress

/-!
The real traces of the entire first pass form an admitted family,
as does the canonical order on them. The well-order assertion is
against arbitrary admitted subfamilies. No simultaneous choice of
representatives is used in the formulas.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} [Adequate D]
    {X : Type} {Γ : Ctx M X} {S : X → Space D}
    {a : X → Obj D} {r : X → M.R} {x y : M.R} {u v : Obj D}

def Traces (x : M.R) (u : Obj D) :=
  (∀ z, mem z u → mem z (omegaObj D)) ∧ ∀ i, mem (natObj D i) u ↔ M.lower i x

def domainReal (D : Basis M) [Adequate D] (x : M.R) := ∃ u : Obj D, Traces x u
def earlierReal (D : Basis M) [Adequate D] (x y : M.R) :=
  ∃ u v : Obj D, Traces x u ∧ Traces y v ∧ before u v

theorem Traces.unique (p : Traces x u) (q : Traces x v) : u=v := by
  refine extensional fun z => ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨i,rfl⟩ := (numbers _).mp (p.1 _ m)
    exact (q.2 _).mpr ((p.2 i).mp m)
  obtain ⟨i,rfl⟩ := (numbers _).mp (q.1 _ m)
  exact (p.2 _).mpr ((q.2 i).mp m)

theorem Traces.inj (p : Traces x u) (q : Traces y u) : x=y :=
  M.real_ext fun i => (p.2 _).symm.trans (q.2 i)

theorem earlier_iff (p : Traces x u) (q : Traces y v) :
    earlierReal D x y ↔ before u v := by
  refine ⟨?_,fun h => ⟨_,_,p,q,h⟩⟩
  rintro ⟨_,_,l,k,h⟩
  exact l.unique p ▸ k.unique q ▸ h

theorem trace_def (s : Visible Γ S) (e : Forward Γ (fun _ => (counts D).next) S)
    (h : Term Γ.real r) (k : Address Γ S a) :
    Simple Γ (fun w => Traces (r w) (a w)) := by
  refine Simple.and (boundedAll s k ?_) (allN ?_)
  · intro Y Δ π n y t
    exact t.mem (s.comp n) ((Address.fixed (ordinal_in (counts D))).up (e.comp n))
  intro Y Δ π m i t
  exact (read_bits (s.comp m) ((Forward.fixed (counts D).le_next).trans (e.comp m))
    (k.comp m) (num t)).iff (Simple.mem t (m.real h))

theorem domain_cost (D : Basis M) [Adequate D] (h : Term Γ.real r) :
    Exist 1 Γ (fun w => domainReal D (r w)) := by
  refine exClass (.const (counts D).next) ?_
  intro Y Δ π m T s e y t
  exact (trace_def s e (m.real h) t).toDef _ _

theorem earlier_cost (D : Basis M) [Adequate D] :
    BinaryAt (M:=M) false 1 (earlierReal D) := by
  intro X Γ x y h k
  refine exClass (.const (counts D).next) ?_
  intro Y Δ π m T s e a t
  refine exClass s ?_
  intro Z Θ ρ n V v l b q
  have d := (e.comp n).trans l
  have u := (t.comp n).up l
  exact ((trace_def v d ((m.trans n).real h) u).and
    ((trace_def v d ((m.trans n).real k) q).and (u.before v q))).toDef _ _

theorem domain_def (D : Basis M) [Adequate D] : Local.Unary (M:=M) (domainReal D) := by
  obtain ⟨F,w⟩ := (domain_cost D (realId M)).realizeR D.t
  exact fun t => (Simple.elem t (Term.const F)).congr fun _ => w _

theorem earlier_def (D : Basis M) [Adequate D] : Local.Binary (M:=M) (earlierReal D) := by
  obtain ⟨F,w⟩ := positive_family D.B.toGround D.t (earlier_cost D)
  exact fun t u => (D.B.edge_def (Term.const F) t u).congr fun _ => w _ _

theorem real_wf (D : Basis M) [Adequate D] : InternalWF M (domainReal D) (earlierReal D) := by
  intro F e
  let P := fun u : Obj D => ∃ x, M.upper x F ∧ Traces x u
  have d : Unary false 1 P := by
    refine ⟨(counts D).next,?_⟩
    intro X Γ S ι s h k
    have p : Address Γ S ι := k id rfl
    refine Simple.toDef (exR ?_) _ _
    intro Y Δ π m x t
    exact (Simple.elem t (Term.const F)).and (trace_def (s.comp m) (h.comp m) t (p.comp m))
  obtain ⟨x,⟨u,k⟩,w⟩ := e
  obtain ⟨v,⟨y,h,q⟩,l⟩ := d.first D.t ⟨u,x,w,k⟩
  refine ⟨y,⟨v,q⟩,h,?_⟩
  rintro z ⟨a,t⟩ r f
  exact l a ((earlier_iff t q).mp r) ⟨z,f,t⟩

theorem real_total (a : domainReal D x) (b : domainReal D y) :
    earlierReal D x y ∨ x=y ∨ earlierReal D y x := by
  obtain ⟨u,p⟩ := a
  obtain ⟨v,q⟩ := b
  rw [earlier_iff p q,earlier_iff q p]
  rcases tri u v with l|rfl|l
  · exact .inl l
  · exact .inr (.inl (p.inj q))
  exact .inr (.inr l)

theorem domain_order (D : Basis M) [Adequate D] :
    Linear M (domainReal D) (earlierReal D) := by
  refine ⟨fun _ h => (real_wf D).no_self D.B.low.singles h,?_,fun _ _ => real_total⟩
  rintro _ _ _ ⟨u,p⟩ ⟨v,q⟩ ⟨w,r⟩ h k
  exact (earlier_iff p r).mpr (trans ((earlier_iff p q).mp h) ((earlier_iff q r).mp k))

#print axioms domain_def
#print axioms domain_order
#print axioms real_wf
end GapStudy.ThreeSort.Local.Obj
