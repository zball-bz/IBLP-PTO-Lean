import ZThree.Correspondence

/-! Comparison of internal order names. Equivalences are witnessed
by actual relations of the Henkin model, even when the ambient
order is ill-founded externally. -/
namespace GapStudy.ThreeSort.Local.Height
open Function
variable {M : Model} {B : Alphabet M} {r : ℕ}
  {A D E H : Height B} {R S : M.R → M.R → Prop} {x y z a b : M.R}

def Le (A D : Height B) := ∃ R, Initial A D R ∧ Covers A R
def Eqv (A D : Height B) := Le A D ∧ Le D A
def Lt (A D : Height B) := Le A D ∧ ¬ Le D A

theorem Le.refl (A : Height B) : Le A A :=
  ⟨_,Initial.identical A,fun _ h => ⟨_,h,rfl⟩⟩

theorem Le.trans (p : Le A D) (q : Le D E) : Le A E := by
  obtain ⟨R,h,u⟩ := p
  obtain ⟨S,k,v⟩ := q
  refine ⟨_,h.join k,?_⟩
  intro x a
  obtain ⟨y,b⟩ := u x a
  obtain ⟨z,c⟩ := v y (h.typed b).2
  exact ⟨z,y,b,c⟩

theorem Le.total (h : LevelCA M (r+1)) (A D : Height B) : Le A D ∨ Le D A :=
  (coverage h A D).imp (fun l => ⟨_,maximal h _ _,l⟩)
    (fun l => ⟨_,(maximal h _ _).reverse,l⟩)

theorem Eqv.refl (A : Height B) : Eqv A A := ⟨Le.refl _,Le.refl _⟩
theorem Eqv.symm (p : Eqv A D) : Eqv D A := ⟨p.2,p.1⟩
theorem Eqv.trans (p : Eqv A D) (q : Eqv D E) : Eqv A E :=
  ⟨p.1.trans q.1,q.2.trans p.2⟩

theorem Lt.irrefl (A : Height B) : ¬ Lt A A := fun p => p.2 p.1

theorem Lt.le_trans (p : Lt A D) (q : Le D E) : Lt A E :=
  ⟨p.1.trans q,fun t => p.2 (q.trans t)⟩

theorem Le.lt_trans (p : Le A D) (q : Lt D E) : Lt A E :=
  ⟨p.trans q.1,fun t => q.2 (t.trans p)⟩

theorem Lt.trans (p : Lt A D) (q : Lt D E) : Lt A E := p.le_trans q.1

theorem trichotomy (h : LevelCA M (r+1)) (A D : Height B) :
    Lt A D ∨ Eqv A D ∨ Lt D A := by
  rcases Le.total h A D with l|l
  · by_cases m : Le D A
    · exact .inr (.inl ⟨l,m⟩)
    exact .inl ⟨l,m⟩
  by_cases m : Le A D
  · exact .inr (.inl ⟨m,l⟩)
  exact .inr (.inr ⟨l,m⟩)

theorem initial_gap (p : Initial A D R) (a : Covers A R)
    (d : D.has x) (m : ∀ y, ¬ R y x) : Lt A D := by
  refine ⟨⟨R,p,a⟩,?_⟩
  rintro ⟨S,q,t⟩
  obtain ⟨z,e⟩ := t _ d
  obtain ⟨w,f⟩ := a _ (q.typed e).2
  have v := (q.join p).rigid (x:=x) (y:=w) ⟨z,e,f⟩
  exact m z (v.symm ▸ f)

theorem eqv_full (p : Initial A D R) (a : Covers A R) (e : Eqv A D) :
    Covers D (flip R) := by
  intro y d
  by_contra n
  exact (initial_gap p a d (fun z u => n ⟨z,u⟩)).2 e.2

noncomputable def cut (A : Height B) (x : M.R) : Height B := (A.initial x).choose

theorem cut_domain (A : Height B) (x y : M.R) :
    (A.cut x).has y ↔ A.has y ∧ A.lt y x := (A.initial x).choose_spec.1 y
theorem cut_order (A : Height B) (x y z : M.R) :
    (A.cut x).lt y z ↔ A.lt y z := (A.initial x).choose_spec.2 y z

theorem cut_inclusion (a : A.has x) :
    Initial (A.cut x) A (fun i j => (A.cut x).has i ∧ i=j) where
  small := fun h k => ((A.cut x).has_def h).and (Simple.eqR h k)
  typed := by
    rintro i _ ⟨d,rfl⟩
    exact ⟨d,((A.cut_domain _ _).mp d).1⟩
  forth := by
    rintro i _ ⟨_,rfl⟩ j e l
    exact ⟨_,(A.cut_order _ _ _).mp l,e,rfl⟩
  back := by
    rintro i _ ⟨d,rfl⟩ j e l
    obtain ⟨p,q⟩ := (A.cut_domain _ _).mp d
    exact ⟨_,(A.cut_order _ _ _).mpr l,(A.cut_domain _ _).mpr ⟨e,A.trans e p a l q⟩,rfl⟩

theorem cut_lt (a : A.has x) : Lt (A.cut x) A :=
  initial_gap (cut_inclusion a) (fun _ h => ⟨_,h,rfl⟩) a
    (by rintro _ ⟨d,rfl⟩;exact A.irrefl _ a ((A.cut_domain _ _).mp d).2)

theorem cut_equiv (p : Initial A D R) (l : R x y) : Eqv (A.cut x) (D.cut y) := by
  let T := fun i j => R i j ∧ A.lt i x
  have a := (p.typed l).1
  have r : Initial (A.cut x) (D.cut y) T := by
    constructor
    · exact fun h k => (p.small h k).and (A.lt_def h (OmegaY.PTO.Gap.SetTree.Term.const _))
    · rintro i j ⟨m,u⟩
      have v := p.typed m
      exact ⟨(A.cut_domain _ _).mpr ⟨v.1,u⟩,(D.cut_domain _ _).mpr ⟨v.2,(p.ordered m l).mp u⟩⟩
    · rintro i j ⟨m,_⟩ k d t
      obtain ⟨h,z⟩ := (A.cut_domain _ _).mp d
      obtain ⟨v,w,u⟩ := p.forth m k h ((A.cut_order _ _ _).mp t)
      exact ⟨v,(D.cut_order _ _ _).mpr w,u,z⟩
    rintro i j ⟨m,u⟩ k d t
    obtain ⟨h,_⟩ := (D.cut_domain _ _).mp d
    obtain ⟨v,w,s⟩ := p.back m k h ((D.cut_order _ _ _).mp t)
    exact ⟨v,(A.cut_order _ _ _).mpr w,s,A.trans (p.typed s).1 (p.typed m).1 a w u⟩
  refine ⟨⟨_,r,?_⟩,⟨_,r.reverse,?_⟩⟩
  · intro i d
    obtain ⟨e,f⟩ := (A.cut_domain _ _).mp d
    obtain ⟨_,_,m⟩ := p.forth l _ e f
    exact ⟨_,m,f⟩
  intro j d
  obtain ⟨e,f⟩ := (D.cut_domain _ _).mp d
  obtain ⟨_,u,m⟩ := p.back l _ e f
  exact ⟨_,m,u⟩

theorem cut_mono (a : A.has x) (b : A.has y) (p : A.lt x y) : Lt (A.cut x) (A.cut y) := by
  let T := fun i j => (A.cut x).has i ∧ i=j
  have q : Initial (A.cut x) (A.cut y) T := by
    constructor
    · exact (cut_inclusion a).small
    · rintro _ _ ⟨d,rfl⟩
      obtain ⟨l,t⟩ := (A.cut_domain _ _).mp d
      exact ⟨d,(A.cut_domain _ _).mpr ⟨l,A.trans l a b t p⟩⟩
    · rintro _ _ ⟨_,rfl⟩ _ h l
      exact ⟨_,(A.cut_order _ _ _).mpr ((A.cut_order _ _ _).mp l),h,rfl⟩
    · rintro _ _ ⟨d,rfl⟩ _ h l
      have m := (A.cut_order _ _ _).mp l
      obtain ⟨d',u⟩ := (A.cut_domain _ _).mp d
      exact ⟨_,(A.cut_order _ _ _).mpr m,(A.cut_domain _ _).mpr
        ⟨((A.cut_domain _ _).mp h).1,A.trans ((A.cut_domain _ _).mp h).1 d' a m u⟩,rfl⟩
  exact initial_gap q (fun _ h => ⟨_,h,rfl⟩) ((A.cut_domain _ _).mpr ⟨a,p⟩)
    (by rintro _ ⟨d,rfl⟩;exact A.irrefl _ a ((A.cut_domain _ _).mp d).2)

#print axioms Le.total
#print axioms cut_lt
#print axioms cut_equiv
#print axioms cut_mono
end GapStudy.ThreeSort.Local.Height
