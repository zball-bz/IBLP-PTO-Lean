import ZThree.COrder

/-!
# Reading finite numerical computations in the old constructible class

A history is an existing constructible graph. A pair in the graph
must be justified either at zero or by a predecessor. Union of
candidate graphs is not needed. Induction is relative to the Henkin
model's natural numbers and permits all second-order formulas.
-/
namespace GapStudy.ThreeSort.Inner.Count
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree SetTree.Build Thin
open Function
variable {N X Y : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    {A : SetTree.Arithmetic W D}
    {Γ : Set (X → Obj A)} {x y z a b g : X → Obj A}
    {r t s i u v f : Obj A}

abbrev Here (A : SetTree.Arithmetic W D) (p : Obj A) := mem p (SetTree.omega A)

def Ternary (P : Obj A → Obj A → Obj A → Prop) :=
  ∀ {X : Type} {Γ : Set (X → Obj A)} {x y z},
    Relative.Term Γ x → Relative.Term Γ y → Relative.Term Γ z →
    Relative.Def Γ (fun j => P (x j) (y j) (z j))

theorem pred_num {i j : N} : Adjoin (num A i) (num A i) (num A j) ↔ A.raw.S i = j := by
  constructor
  · intro t
    exact SetTree.injective A (SetTree.ext fun x => (successor _ _ _).trans (t _).symm)
  rintro rfl
  exact successor A _

theorem is_num (A : SetTree.Arithmetic W D) (n : N) : Here A (num A n) :=
  (numbers _ _).mpr ⟨_,rfl⟩

def Good (step : Obj A → Obj A → Obj A → Prop) (a b g : Obj A) :=
  ∀ i, Here A i → ∀ u, Here A u → Graph.Entry (V A) g i u →
    (i = num A A.raw.zero ∧ u=b) ∨ ∃ j, Here A j ∧ ∃ z, Here A z ∧
      Adjoin j j i ∧ Graph.Entry (V A) g j z ∧ step a z u

def Iter (step : Obj A → Obj A → Obj A → Prop) (a b i u : Obj A) :=
  ∃ g, L g ∧ Good step a b g ∧ Graph.Entry (V A) g i u

variable {step : Obj A → Obj A → Obj A → Prop}

theorem good_def (p : Ternary step) (ha : Relative.Term Γ a)
    (hb : Relative.Term Γ b) (hg : Relative.Term Γ g) :
    Relative.Def Γ (fun x => Good step (a x) (b x) (g x)) := by
  refine Relative.allMem (Relative.Term.const (omega_L A)) ?_
  intro Y Δ π m i hi
  refine Relative.allMem (Relative.Term.const (omega_L A)) ?_
  intro Z Θ ρ n u hu
  let d := m.trans n
  have l := hi.comp n
  refine (Relative.Def.entry (hg.comp d) l hu).imp
    (((Relative.Def.eq l (Relative.Term.const (num_L _ _))).and (Relative.Def.eq hu (hb.comp d))).or
      (Relative.exMem (Relative.Term.const (omega_L A)) ?_))
  intro T Λ τ r j hj
  refine Relative.exMem (Relative.Term.const (omega_L A)) ?_
  intro S Ξ σ s v hv
  let e := r.trans s
  exact (Relative.Def.adjoin (hj.comp s) (hj.comp s) (l.comp e)).and
    ((Relative.Def.entry (hg.comp (d.trans e)) (hj.comp s) hv).and
      (p (ha.comp (d.trans e)) hv (hu.comp e)))

theorem iter_def (p : Ternary step) (ha : Relative.Term Γ a) (hb : Relative.Term Γ b)
    (hx : Relative.Term Γ x) (hy : Relative.Term Γ y) :
    Relative.Def Γ (fun j => Iter step (a j) (b j) (x j) (y j)) := by
  refine Relative.exL ?_
  intro Y Δ π m u h
  exact (good_def p (ha.comp m) (hb.comp m) h).and
    (Relative.Def.entry h (hx.comp m) (hy.comp m))

theorem start (l : L t) :
    Iter step r t (num A A.raw.zero) t := by
  let o := num A A.raw.zero
  have a : L o := num_L _ _
  obtain ⟨g,h⟩ := adjoin o (pair o t)
  refine ⟨g,a.add (a.pair l) h,?_,(adjoin_entry h _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i _ u _ e
  rcases (adjoin_entry h _ _).mp e with m|q
  · exact (SetTree.zero A _ (entry_iff.mp m)).elim
  exact .inl q

theorem advance (h : Iter step r t i u) (z : Here A i) (a : Here A u)
    (l : L s) (b : L v) (e : Adjoin i i s) (d : step r u v) :
    Iter step r t s v := by
  obtain ⟨g,k,m,w⟩ := h
  obtain ⟨q,f⟩ := adjoin g (pair s v)
  refine ⟨q,k.add (l.pair b) f,?_,(adjoin_entry f _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro j hj y hy h
  rcases (adjoin_entry f _ _).mp h with n|⟨rfl,rfl⟩
  · rcases m j hj y hy n with w|⟨i,hi,x,hx,p,q',c⟩
    · exact .inl w
    exact .inr ⟨i,hi,x,hx,p,(adjoin_entry f _ _).mpr (.inl q'),c⟩
  exact .inr ⟨_,z,_,a,e,(adjoin_entry f _ _).mpr (.inl w),d⟩

theorem iter_pull (p : Ternary step) (l : L r) (m : L t) :
    SetTree.Relation (fun x y => L x ∧ L y ∧ Iter step r t x y) :=
  Relative.Binary.pull (fun h k => iter_def p (Relative.Term.const l) (Relative.Term.const m) h k)

structure Evaluates (A : SetTree.Arithmetic W D) (op : N → N) : Prop where
  readable : ∀ {X : Type} {Γ : SetTree.Ctx D X} {x y},
    SetTree.Term Γ.num x → SetTree.Term Γ.num y →
    SetTree.Def A Γ (fun z => op (x z) = y z)

variable {op : N → N}

theorem sound (p : Ternary step) (l : L r) (q : Evaluates A op)
    (base : t = num A (op A.raw.zero))
    (s : ∀ i j, step r (num A (op i)) (num A j) ↔ op (A.raw.S i) = j)
    (i j : N) (u : Iter step r t (num A i) (num A j)) : op i = j := by
  have v : L t := base.symm ▸ num_L A _
  let P := fun i => ∀ j, Iter step r t (num A i) (num A j) → op i = j
  have d : SetTree.Def A (SetTree.single D) P := by
    refine SetTree.allN ?_
    intro X Γ π m j h
    have w := m.num (arg D)
    have z := (iter_pull p l v) (Expr.num A w) (Expr.num A h)
    exact (z.congr (Q:=fun x => Iter step r t (num A (π x)) (num A (j x)))
      (fun _ => and_iff_right (num_L _ _) |>.trans (and_iff_right (num_L _ _)))).imp (q.readable w h)
  refine A.nat_induct _ d.close ?_ i j u
  rintro a ih b ⟨g,lg,k,h⟩
  rcases k _ (is_num _ a) _ (is_num _ b) h with ⟨z,m⟩|⟨a',ha,b',hb,h',e,y⟩
  · obtain rfl := SetTree.injective A z
    exact (SetTree.injective A (m.trans base)).symm
  obtain ⟨u,rfl⟩ := (numbers A _).mp ha
  obtain ⟨v,rfl⟩ := (numbers A _).mp hb
  obtain rfl := pred_num.mp h'
  obtain rfl := ih u (A.lt_succ _) v ⟨g,lg,k,e⟩
  exact (s _ _).mp y

theorem total (p : Ternary step) (l : L r) (q : Evaluates A op)
    (base : t = num A (op A.raw.zero))
    (s : ∀ i j, step r (num A (op i)) (num A j) ↔ op (A.raw.S i) = j)
    (i : N) : Iter step r t (num A i) (num A (op i)) := by
  have v : L t := base.symm ▸ num_L A _
  let P := fun i => ∃ j, Iter step r t (num A i) (num A j) ∧ op i = j
  have d : SetTree.Def A (SetTree.single D) P := by
    refine SetTree.exN ?_
    intro X Γ π m j h
    have w := m.num (arg D)
    have z := (iter_pull p l v) (Expr.num A w) (Expr.num A h)
    exact (z.congr (Q:=fun x => Iter step r t (num A (π x)) (num A (j x)))
      (fun _ => and_iff_right (num_L _ _) |>.trans (and_iff_right (num_L _ _)))).and (q.readable w h)
  have a : ∀ i, P i := by
    refine SetTree.nat_induct d ?_ ?_
    · exact ⟨_,base ▸ (start (step:=step) (r:=r) v),rfl⟩
    intro i h
    obtain ⟨j,f,rfl⟩ := h
    exact ⟨_,advance f (is_num _ _) (is_num _ _) (num_L _ _) (num_L _ _)
      (successor _ _) ((s _ _).mpr rfl),rfl⟩
  obtain ⟨j,w,rfl⟩ := a i
  exact w

theorem exact_iteration (p : Ternary step) (l : L r) (q : Evaluates A op)
    (base : t = num A (op A.raw.zero))
    (s : ∀ i j, step r (num A (op i)) (num A j) ↔ op (A.raw.S i) = j)
    (i j : N) : Iter step r t (num A i) (num A j) ↔ op i = j :=
  ⟨sound p l q base s i j,fun e => e ▸ total p l q base s i⟩

#print axioms exact_iteration
end GapStudy.ThreeSort.Inner.Count
