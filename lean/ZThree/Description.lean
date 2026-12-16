import ZThree.TagOrder

/-! Descriptions by an active operation and two object parameters.
Indices in the underlying model need not be standard numerals.
Any non-listed index yields the empty set, which is already old
at every nonempty stage.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Program Production Ledger
open OneY.PairPTO.ACA
variable {M : Model} {D : Basis M} {S : Space D}
    {a b x y z : Obj D} {p : Clause} {i j : M.N}

def Acts (D : Basis M) (i : M.N) (p : Clause) :=
  p ∈ D.ops ∧ ∀ (V : View M) x y z, fire D.B D.ops i V x y z ↔ p.query V x y z

def Description (S : Space D) (x : Obj D) (i : M.N) (a b : Obj D) :=
  Inside S a ∧ Inside S b ∧ ∃ p, Acts D i p ∧ Result S p a b x

def Prior (i : M.N) (a b : Obj D) (j : M.N) (x y : Obj D) :=
  M.pred lessIndex i j ∨ i=j ∧ (before a x ∨ a=x ∧ before b y)

def Principal (S : Space D) (x : Obj D) (i : M.N) (a b : Obj D) :=
  Description S x i a b ∧ ∀ j c d, Description S x j c d → ¬ Prior j c d i a b

noncomputable section
def request (S : Space D) (i : M.N) (a b : S.Label) :=
  label D.B i (move S.le_next a).val (move S.le_next b).val

theorem request_legal (i : M.N) (a b : S.Label) : (options S).has (request S i a b) :=
  (legal _).mpr ⟨.inl (old_image a),.inl (old_image b)⟩

theorem request_order (i : M.N) (a b : S.Label) (j : M.N) (x y : S.Label) :
    (options S).lt (request S i a b) (request S j x y) ↔
    Prior i (place S a) (place S b) j (place S x) (place S y) := by
  have l (a b : S.Label) :
      S.old.lt (move S.le_next a).val (move S.le_next b).val ↔ before (place S a) (place S b) :=
    (S.first_map.order _ _ _ _ (mapped _ _) (mapped _ _)).symm.trans (before_at _ _).symm
  refine (Program.order _).trans ?_
  unfold Prior
  rw [l,l,Subtype.val_inj,(move_inj _).eq_iff,(place_injective _).eq_iff]

theorem query_read (h : Acts D i p) (a b z : S.Label) :
    (options S).mem (move S.le_next z).val (request S i a b) ↔
      On S (values (place S z) (place S a) (place S b)) p := by
  rw [options,request,Program.entry (request_legal _ _ _),and_iff_right (old_image _),h.2]
  refine Iff.trans ?_ (read_values p a b z)
  apply Iff.symm
  apply Clause.transfer _ S.first_map
  intro k
  unfold Clause.args
  split_ifs <;> exact mapped _ _

theorem Tagged.result {a b : S.Label} (t : Tagged S x (request S i a b)) (h : Acts D i p) :
    Result S p (place S a) (place S b) x := by
  intro z
  rw [t.entries]
  constructor
  · rintro ⟨j,rfl,v⟩
    exact ⟨⟨_,rfl⟩,(query_read h _ _ _).mp v⟩
  rintro ⟨⟨j,rfl⟩,v⟩
  exact ⟨_,rfl,(query_read h _ _ _).mpr v⟩

theorem Tagged.principal {a b : S.Label} (t : Tagged S x (request S i a b)) (h : Acts D i p) :
    Principal S x i (place S a) (place S b) := by
  refine ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,p,h,t.result h⟩,?_⟩
  rintro j _ _ ⟨⟨c,rfl⟩,⟨d,rfl⟩,q,g,f⟩ l
  refine t.first (request_legal j c d) ?_ ((request_order _ _ _ _ _ _).mpr l)
  intro z
  exact (f _).trans ((and_iff_right (show Inside S (place S z) from ⟨_,rfl⟩)).trans
    (query_read g _ _ _).symm)

variable [Adequate D]

theorem old_empty (h : ∃ x, Inside S x) : ∃ y, Inside S y ∧ ∀ z, ¬mem z y := by
  obtain ⟨x,b⟩ := h
  obtain ⟨y,v,t⟩ := regular (level S) ⟨x,(mem_level _ _).mpr b⟩
  have a := (mem_level _ _).mp v
  exact ⟨y,a,fun z h => t _ h ((mem_level _ _).mpr (a.down h))⟩

theorem active_tag (n : ∃ z, Inside S z) (d : NewAt S x) :
    ∃ i, ∃ a b : S.Label, Tagged S x (request S i a b) ∧
      ∃ p, Acts D i p := by
  obtain ⟨q,t⟩ := d.tagged
  obtain ⟨i,a,b,rfl,h,k⟩ := unfold_label t.fresh.1
  obtain ⟨_,⟨j,rfl⟩⟩ := n
  have l (a) (h : (Axis.arguments D.B S.old).has a) :=
    old_onto (h.resolve_right (fun u => u.1 ⟨_,old_image j⟩))
  obtain ⟨c,rfl⟩ := l _ h
  obtain ⟨v,rfl⟩ := l _ k
  rcases Program.active D.B D.ops i with ⟨p,m,w⟩|u
  · exact ⟨i,c,v,t,p,m,w⟩
  obtain ⟨y,b,s⟩ := old_empty (S:=S) ⟨_,⟨j,rfl⟩⟩
  have e : x=y := by
    refine extensional fun z => iff_of_false ?_ (s _)
    intro g
    obtain ⟨m,_,f⟩ := (t.entries z).mp g
    exact u _ _ _ _ ((Program.entry (request_legal i c v)).mp f).2
  exact (d.2 (e.symm ▸ b)).elim

end
#print axioms Tagged.principal
#print axioms active_tag
end GapStudy.ThreeSort.Local.Obj
