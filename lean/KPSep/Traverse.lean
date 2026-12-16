import KPSep.Turn

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

namespace KP
variable [Nonempty U] (M : KP V) (l : Head.Omega V w) (m0 : Mem V z w)

def Visits (i j : U) := ∃ n, Mem V n w ∧ ∃ x,
    (M.walk l m0).Value w n x ∧ Graph.Pair V x i j

include M l m0
theorem walk_value : Binary V ((M.walk l m0).Value w) :=
  Process.positive M (M.walk l m0) (E1.bounded (check_Couple (.const _) ident)) _

theorem visits (p : Term Γ f) (q : Term Γ f0) :
    E1 V Γ (fun y => M.Visits l m0 (f y) (f0 y)) := by
  unfold Visits
  refine E1.below_some M (.const w) (E1.exists' M (E1.and M ?_ (E1.bounded (by kp_form))))
  exact (M.walk_value l m0).read ((Term.snd _ id).fst id) (.snd _ _)

theorem at_zero (b : Zero V z) : M.Visits l m0 z z := by
  obtain ⟨u,p⟩ := (M.walk l m0).total M l z m0
  exact ⟨z,m0,_,p,p.first m0 b⟩

theorem visit_next (p : M.Visits l m0 i j) (q : Turn V i j x y) : M.Visits l m0 x y := by
  obtain ⟨n,h,r,u,d⟩ := p
  obtain ⟨e,a,k⟩ := l.1.2 _ h
  obtain ⟨s,v⟩ := (M.walk l m0).total M l _ a
  have b : Sweep V w r s := u.step M l h k v
  obtain ⟨_,_,_,_,z,_,_,_,_,t,f⟩ := b
  obtain ⟨rfl,rfl⟩ := d.injective z
  obtain ⟨rfl,rfl⟩ := M.same_turn q f
  exact ⟨_,a,s,v,t⟩

theorem in_row (zero : Zero V z) (base : M.Visits l m0 z j) (hj : Mem V j w) :
    ∀ i, Mem V i w → Upto V j i → M.Visits l m0 i j := by
  have d := M.visits l m0 (Γ:={id}) ident (.const j)
  refine M.nat_induct l ((FO.small (check_Upto (Term.const j) ident)).imp d.first) ?_ ?_
  · intro x z0 _
    exact M.zero_eq zero z0 ▸ base
  intro i _ ih x s u
  have k := u.sub (PairLex.member_ord (M.omega_ord l) hj) ((s _).mpr (.inr rfl))
  have r := M.visit_next l m0 (ih (.inl k)) (.inl ⟨k,rfl,rfl⟩)
  exact M.visit_next l m0 r (.inr (.inl ⟨k,s,rfl⟩))

theorem start_row (zero : Zero V z) :
    ∀ j, Mem V j w → M.Visits l m0 z j := by
  refine M.nat_induct l (M.visits l m0 (.const z) ident).first
    (fun _ h => M.zero_eq zero h ▸ M.at_zero l m0 zero) ?_
  intro i v n j h
  have k := M.in_row l m0 zero n v i v (.inr rfl)
  exact M.visit_next l m0 k (.inr (.inr ⟨rfl,zero,h⟩))

theorem walk_all (zero : Zero V z) (hi : Mem V i w) (hj : Mem V j w) : M.Visits l m0 i j := by
  have o := M.omega_ord l
  rcases M.compare (PairLex.member_ord o hi) (PairLex.member_ord o hj) with a|rfl|a
  · exact M.in_row l m0 zero (M.start_row l m0 zero _ hj) hj _ hi (.inl a)
  · exact M.in_row l m0 zero (M.start_row l m0 zero _ hj) hj _ hi (.inr rfl)
  have p := M.in_row l m0 zero (M.start_row l m0 zero _ hi) hi _ hj (.inl a)
  exact M.visit_next l m0 p (.inl ⟨a,rfl,rfl⟩)

#print axioms walk_all
end KP

end
end GapStudy.Separation
