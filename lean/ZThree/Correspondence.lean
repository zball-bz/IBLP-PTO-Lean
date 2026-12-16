import ZThree.Comparing

/-! The checks for a partial initial isomorphism are low. Taking the
union of the represented isomorphisms therefore costs only one
existential family block, regardless of the two heights compared. -/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M}
    {A D : Height B} {R : M.R → M.R → Prop} {x y : M.R}
    {X : Type} {Γ : Ctx M X} {d e r s f : X → M.F}

def Forth (B : Alphabet M) (r d e s f : M.F) (rev : Bool) : Prop :=
  let W := fun i j => if rev then B.edge f j i else B.edge f i j
  ∀ x y, W x y → M.upper x r ∧ M.upper y e ∧
    ∀ a, M.upper a r → B.edge d a x → ∃ b, B.edge s b y ∧ W a b

def Aligned (B : Alphabet M) (r d e s f : M.F) :=
  Forth B r d e s f false ∧ Forth B e s r d f true

theorem forth_def (B : Alphabet M)
    (p : Term Γ.fam r) (q : Term Γ.fam d) (u : Term Γ.fam e)
    (v : Term Γ.fam s) (w : Term Γ.fam f) (rev : Bool) :
    Simple Γ (fun i => Forth B (r i) (d i) (e i) (s i) (f i) rev) := by
  let W := fun i x y => if rev then B.edge (f i) y x else B.edge (f i) x y
  have h : ∀ {Y : Type} {Δ : Ctx M Y} {π : Y → X}, Map Δ Γ π →
      ∀ {a b}, Term Δ.real a → Term Δ.real b → Simple Δ (fun y => W (π y) (a y) (b y)) := by
    intro Y Δ π t a b l m
    cases rev
    · exact B.edge_def (t.fam w) l m
    exact B.edge_def (t.fam w) m l
  refine allR ?_
  intro Y Δ π m a l
  refine allR ?_
  intro Z Θ ρ n b k
  let t := m.trans n
  refine (h t (n.real l) k).imp ((Simple.elem (n.real l) (t.fam p)).and
    ((Simple.elem k (t.fam u)).and (allR ?_)))
  intro U Ξ σ o z c
  let d' := t.trans o
  refine (Simple.elem c (d'.fam p)).imp
    ((B.edge_def (d'.fam q) c ((n.trans o).real l)).imp (exR ?_))
  intro S Λ ξ j y g
  exact (B.edge_def ((d'.trans j).fam v) g ((o.trans j).real k)).and
    (h (d'.trans j) (j.real c) g)

theorem aligned_def (B : Alphabet M)
    (p : Term Γ.fam r) (q : Term Γ.fam d) (u : Term Γ.fam e)
    (v : Term Γ.fam s) (w : Term Γ.fam f) :
    Simple Γ (fun i => Aligned B (r i) (d i) (e i) (s i) (f i)) :=
  (forth_def B p q u v w false).and (forth_def B u v p q w true)

theorem aligned_iff (A D : Height B) (g : M.F) :
    Aligned B A.carrier A.rel D.carrier D.rel g ↔ Initial A D (B.edge g) := by
  constructor
  · intro a
    exact ⟨fun l r => B.edge_def (Term.const g) l r,
      fun h => ⟨(a.1 _ _ h).1,(a.1 _ _ h).2.1⟩,
      fun h => (a.1 _ _ h).2.2,fun h => (a.2 _ _ h).2.2⟩
  intro r
  exact ⟨fun _ _ h => ⟨(r.typed h).1,(r.typed h).2,r.forth h⟩,
    fun _ _ h => ⟨(r.typed h).2,(r.typed h).1,r.back h⟩⟩

def Correspond (A D : Height B) (x y : M.R) :=
  ∃ R, Initial A D R ∧ R x y

theorem coded {R : M.R → M.R → Prop} (r : Initial A D R) :
    ∃ F, Aligned B A.carrier A.rel D.carrier D.rel F ∧ B.edge F = R := by
  obtain ⟨F,l⟩ := binary_family B r.small
  have e : B.edge F = R := funext fun x => funext fun y => propext (l x y)
  exact ⟨F,(aligned_iff A D F).mpr (e.symm ▸ r),e⟩

theorem encoded (A D : Height B) (x y : M.R) :
    Correspond A D x y ↔ ∃ F, Aligned B A.carrier A.rel D.carrier D.rel F ∧ B.edge F x y := by
  constructor
  · rintro ⟨R,h,q⟩
    obtain ⟨F,r,e⟩ := coded h
    exact ⟨F,r,e.symm ▸ q⟩
  rintro ⟨F,h,p⟩
  exact ⟨_,(aligned_iff _ _ _).mp h,p⟩

theorem correspond_def (A D : Height B) : BinaryAt (M:=M) false 1 (Correspond A D) := by
  intro X Γ a b p q
  simp only [encoded]
  refine exF ?_
  intro Y Δ π m f u
  exact ((aligned_def B (Term.const A.carrier) (Term.const A.rel) (Term.const D.carrier)
    (Term.const D.rel) u).and (B.edge_def u (m.real p) (m.real q))).toDef _ _

theorem maximal {i : ℕ} (t : LevelCA M (i+1)) (A D : Height B) :
    Initial A D (Correspond A D) := by
  obtain ⟨F,h⟩ := positive_family B (t.weaken (show 1 ≤ i+1 by omega)) (correspond_def A D)
  constructor
  · exact fun a b => (B.edge_def (Term.const F) a b).congr fun _ => h _ _
  · rintro _ _ ⟨R,r,p⟩
    exact r.typed p
  · rintro _ _ ⟨R,r,p⟩ _ a b
    obtain ⟨_,l,e⟩ := r.forth p _ a b
    exact ⟨_,l,R,r,e⟩
  rintro _ _ ⟨R,r,p⟩ _ a b
  obtain ⟨_,l,e⟩ := r.back p _ a b
  exact ⟨_,l,R,r,e⟩

theorem coverage {i : ℕ} (t : LevelCA M (i+1)) (A D : Height B) :
    Covers A (Correspond A D) ∨ Covers D (flip (Correspond A D)) := by
  let R := Correspond A D
  have r : Initial A D R := maximal t A D
  by_contra n
  obtain ⟨x,a,l,u⟩ := r.least_gap (fun e => n (.inl e))
  obtain ⟨y,b,m,v⟩ := r.reverse.least_gap (fun e => n (.inr e))
  let S := fun i j => R i j ∨ i=x ∧ j=y
  have s : Initial A D S := by
    constructor
    · exact fun p q => (r.small p q).or ((Simple.eqR p (Term.const x)).and
        (Simple.eqR q (Term.const y)))
    · rintro _ _ (h|⟨rfl,rfl⟩)
      · exact r.typed h
      exact ⟨a,b⟩
    · rintro _ _ (h|⟨rfl,rfl⟩) z dz t
      · obtain ⟨_,q,p⟩ := r.forth h z dz t
        exact ⟨_,q,.inl p⟩
      obtain ⟨i,k⟩ := u z dz t
      exact ⟨i,r.reverse.dominates b m k,.inl k⟩
    rintro _ _ (h|⟨rfl,rfl⟩) z dz t
    · obtain ⟨_,q,p⟩ := r.back h z dz t
      exact ⟨_,q,.inl p⟩
    obtain ⟨i,k⟩ := v z dz t
    exact ⟨i,r.dominates a l k,.inl k⟩
  exact l y ⟨S,s,.inr ⟨rfl,rfl⟩⟩

#print axioms aligned_iff
#print axioms correspond_def
#print axioms maximal
#print axioms coverage
end GapStudy.ThreeSort.Local.Height
