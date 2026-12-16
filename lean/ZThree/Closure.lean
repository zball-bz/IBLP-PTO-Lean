import ZThree.OneStep

/-! A clause evaluated on an actual stage yields an object of the
interpreted class, lying in the next stage, with exactly the specified
old elements. All parameters of the clause are from that stage. -/
namespace GapStudy.ThreeSort.Local.Obj
open Program Ledger Space Function
variable {M : Model} {D : Basis M} {S : Space D} {p : Clause}
  {x y z : Obj D}

def On (S : Space D) (v : ℕ → Obj D) : Clause → Prop
  | .eq i j => v i = v j
  | .mem i j => mem (v i) (v j)
  | .earlier i j => before (v i) (v j)
  | .and p q => On S v p ∧ On S v q
  | .neg p => ¬ On S v p
  | .ex i p => ∃ x, Inside S x ∧ On S (update v i x) p

theorem on_clause (S : Space D) (p : Clause) (σ : ℕ → S.Label) :
    p.eval S.model (Subtype.val ∘ σ) ↔ On S (place S ∘ σ) p := by
  induction p generalizing σ with
  | eq => exact (Subtype.ext_iff.symm.trans (place_injective S).eq_iff.symm)
  | mem => exact (mem_at _ _).symm
  | earlier => exact (before_at _ _).symm
  | neg _ ih => exact not_congr (ih σ)
  | and _ _ ih jh => exact and_congr (ih σ) (jh σ)
  | ex i p ih =>
    have e (x : S.Label) : p.eval S.model (update (Subtype.val ∘ σ) i x.val) ↔
        On S (update (place S ∘ σ) i (place S x)) p := by
      have a : update (Subtype.val ∘ σ) i x.val = Subtype.val ∘ update σ i x := by
        funext j
        by_cases h : j=i <;> simp [h]
      have b : update (place S ∘ σ) i (place S x) = place S ∘ update σ i x := by
        funext j
        by_cases h : j=i <;> simp [h]
      rw [a,b,ih]
    rw [Clause.eval,On]
    constructor
    · rintro ⟨x,l,h⟩
      exact ⟨_,⟨_,rfl⟩,(e ⟨x,l⟩).mp h⟩
    rintro ⟨_,⟨x,rfl⟩,h⟩
    exact ⟨x.val,x.property,(e x).mpr h⟩

def values (z x y : Obj D) (i : ℕ) := if i=0 then z else if i=1 then x else y

theorem read_values (p : Clause) (a b c : S.Label) :
    p.query S.model a.val b.val c.val ↔ On S (values (place S c) (place S a) (place S b)) p := by
  let σ := fun i : ℕ => if i=0 then c else if i=1 then a else b
  have e : Clause.args c.val a.val b.val = Subtype.val ∘ σ := by
    funext i
    simp [σ,Clause.args,apply_ite Subtype.val]
  have q : values (place S c) (place S a) (place S b) = place S ∘ σ := by
    funext i
    simp [σ,values,apply_ite (place S)]
  rw [Clause.query,e,q,on_clause]

theorem make_at (S : Space D) (u : p ∈ D.ops)
    (a b : M.R) (m : (Axis.arguments D.B S.old).has a)
    (n : (Axis.arguments D.B S.old).has b) :
    ∃ c : S.next.Label, ∀ z,
      mem z (place S.next c) ↔
      ∃ j : S.Label, place S j=z ∧ p.query S.old a b (move S.le_next j).val := by
  obtain ⟨c,k,e⟩ := Program.closure S.next.valid S.h.has_tip u m n
  let y : S.next.Label := ⟨c,k⟩
  have f : ∀ w, S.next.model.mem w c ↔ S.old.has w ∧ p.query S.old a b w := e
  refine ⟨y,fun z => ?_⟩
  constructor
  · intro w
    obtain ⟨x,rfl⟩ := Inside.down (S:=S.next) (y:=place S.next y) ⟨_,rfl⟩ w
    obtain ⟨l,t⟩ := (f _).mp ((mem_at x y).mp w)
    obtain ⟨j,q⟩ := Space.old_onto l
    have g : move S.le_next j = x := Subtype.ext q
    exact ⟨j,(place_move S.le_next j).symm.trans (congrArg _ g),by rw [g];exact t⟩
  rintro ⟨j,rfl,d⟩
  rw [←place_move S.le_next j,mem_at]
  exact (f _).mpr ⟨old_image j,d⟩

theorem realize (s : p ∈ D.ops) (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S.next u ∧ ∀ z, mem z u ↔ Inside S z ∧ On S (values z x y) p := by
  obtain ⟨m,rfl⟩ := a
  obtain ⟨n,rfl⟩ := b
  obtain ⟨c,f⟩ := make_at S s (move S.le_next m).val (move S.le_next n).val
    (.inl (old_image m)) (.inl (old_image n))
  have g (j : S.Label) :
      p.query S.old (move S.le_next m).val (move S.le_next n).val (move S.le_next j).val ↔
      On S (values (place S j) (place S m) (place S n)) p := by
    refine Iff.trans ?_ (read_values p m n j)
    apply Iff.symm
    apply Clause.transfer _ S.first_map
    intro i
    unfold Clause.args
    split_ifs <;> exact mapped _ _
  refine ⟨_,⟨c,rfl⟩,fun z => (f z).trans ?_⟩
  constructor
  · rintro ⟨j,rfl,k⟩
    exact ⟨⟨_,rfl⟩,(g j).mp k⟩
  rintro ⟨⟨j,rfl⟩,u⟩
  exact ⟨_,rfl,(g j).mpr u⟩

theorem carrier (S : Space D) (h : Clause.eq 0 0 ∈ D.ops) :
    ∃ x, Inside S.next x ∧ ∀ z, mem z x ↔ Inside S z := by
  obtain ⟨a,d⟩ := Axis.args D.B S.old
  obtain ⟨b,t⟩ := make_at S h a a d d
  refine ⟨_,⟨b,rfl⟩,fun z => (t z).trans ?_⟩
  exact ⟨fun ⟨j,u,_⟩ => ⟨_,u⟩,fun ⟨j,u⟩ => ⟨j,u,rfl⟩⟩

#print axioms realize
#print axioms carrier
end GapStudy.ThreeSort.Local.Obj
