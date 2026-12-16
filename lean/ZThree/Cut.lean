import ZThree.Preorder

/-!
Realization of every smaller type at one point. No metatheoretic
well-order or assignment of an ordinal to a model's order is used.
-/
namespace GapStudy.ThreeSort.Local.Height
open Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {r : ℕ}
  {A D E H : Height B} {R S : M.R → M.R → Prop} {x y z a b : M.R}

theorem lt_iff_cut : Lt A D ↔ ∃ x, D.has x ∧ Eqv A (D.cut x) := by
  constructor
  · rintro ⟨⟨R,p,v⟩,n⟩
    obtain ⟨x,a,m,t⟩ := p.reverse.least_gap (fun u => n ⟨_,p.reverse,u⟩)
    have j : Initial A (D.cut x) R := by
      refine ⟨p.small,?_,?_,?_⟩
      · intro i k l
        exact ⟨(p.typed l).1,(D.cut_domain x _).mpr
          ⟨(p.typed l).2,p.reverse.dominates a m l⟩⟩
      · intro i k l b hb w
        obtain ⟨z,e,u⟩ := p.forth l b hb w
        exact ⟨_,(D.cut_order x _ _).mpr e,u⟩
      intro i k l b hb w
      exact p.back l b ((D.cut_domain _ _).mp hb).1 ((D.cut_order _ _ _).mp w)
    refine ⟨x,a,⟨_,j,v⟩,_,j.reverse,?_⟩
    intro b l
    obtain ⟨u,h⟩ := (D.cut_domain _ _).mp l
    exact t b u h
  rintro ⟨x,p,q⟩
  exact q.1.lt_trans (cut_lt p)

theorem below_iff {r : ℕ} (t : LevelCA M (r+1)) : ¬ Le D A ↔ Lt A D := by
  exact ⟨fun n => ⟨(Le.total t A D).resolve_right n,n⟩,fun x => x.2⟩

theorem cut_injective (a : A.has x) (b : A.has y) (e : Eqv (A.cut x) (A.cut y)) : x=y := by
  rcases A.tri a b with h|h|h
  · exact ((cut_mono a b h).2 e.2).elim
  · exact h
  exact ((cut_mono b a h).2 e.1).elim

theorem lt_cut (a : A.has x) (b : A.has y) : Lt (A.cut x) (A.cut y) ↔ A.lt x y := by
  constructor
  · intro q
    rcases A.tri a b with h|rfl|h
    · exact h
    · exact (Lt.irrefl _ q).elim
    exact (q.2 (cut_mono b a h).1).elim
  exact cut_mono a b

theorem cut_of_cut (a : A.has x) (b : A.has y) (l : A.lt x y) :
    Eqv ((A.cut y).cut x) (A.cut x) :=
  cut_equiv (cut_inclusion b) ⟨(A.cut_domain _ _).mpr ⟨a,l⟩,rfl⟩

theorem le_point (u : Le A D) (a : A.has x) : ∃ y, D.has y ∧ Eqv (A.cut x) (D.cut y) := by
  obtain ⟨R,h,m⟩ := u
  obtain ⟨y,e⟩ := m x a
  exact ⟨y,(h.typed e).2,cut_equiv h e⟩

theorem point_eq (a : A.has x) (b : D.has y) (e : Eqv (A.cut x) (D.cut y)) :
    Correspond A D x y := by
  obtain ⟨R,p,q⟩ := e.1
  have k := eqv_full p q e
  let S := fun i j => R i j ∨ i=x ∧ j=y
  have h : Initial A D S := by
    constructor
    · exact fun u v => (p.small u v).or ((Simple.eqR u (Term.const _)).and (Simple.eqR v (Term.const _)))
    · rintro _ _ (t|⟨rfl,rfl⟩)
      · exact ⟨((A.cut_domain _ _).mp (p.typed t).1).1,((D.cut_domain _ _).mp (p.typed t).2).1⟩
      exact ⟨a,b⟩
    · rintro i j (t|⟨rfl,rfl⟩) z m l
      · obtain ⟨d,u⟩ := (A.cut_domain _ _).mp (p.typed t).1
        have f := (A.cut_domain x _).mpr ⟨m,A.trans m d a l u⟩
        obtain ⟨v,c,r⟩ := p.forth t z f ((A.cut_order _ _ _).mpr l)
        exact ⟨v,(D.cut_order _ _ _).mp c,.inl r⟩
      obtain ⟨v,c⟩ := q z ((A.cut_domain _ _).mpr ⟨m,l⟩)
      exact ⟨v,((D.cut_domain _ _).mp (p.typed c).2).2,.inl c⟩
    rintro i j (t|⟨rfl,rfl⟩) z m l
    · obtain ⟨d,u⟩ := (D.cut_domain _ _).mp (p.typed t).2
      have f := (D.cut_domain y _).mpr ⟨m,D.trans m d b l u⟩
      obtain ⟨v,c,r⟩ := p.back t z f ((D.cut_order _ _ _).mpr l)
      exact ⟨v,(A.cut_order _ _ _).mp c,.inl r⟩
    obtain ⟨v,c⟩ := k z ((D.cut_domain _ _).mpr ⟨m,l⟩)
    exact ⟨v,((A.cut_domain _ _).mp (p.typed c).1).2,.inl c⟩
  exact ⟨S,h,.inr ⟨rfl,rfl⟩⟩

theorem point_iff (a : A.has x) (b : D.has y) :
    Correspond A D x y ↔ Eqv (A.cut x) (D.cut y) :=
  ⟨fun ⟨_,p,q⟩ => cut_equiv p q,point_eq a b⟩

/-- If each element of a height is bounded by the same height then
the whole height is no greater than that bound. -/
theorem le_of_cuts (t : LevelCA M (r+1)) (h : ∀ x, A.has x → Lt (A.cut x) D) :
    Le A D := by
  by_contra b
  obtain ⟨x,m,e⟩ := lt_iff_cut.mp ((below_iff t).mp b)
  exact (h x m).2 e.1

#print axioms lt_iff_cut
#print axioms point_iff
#print axioms le_of_cuts
end GapStudy.ThreeSort.Local.Height
