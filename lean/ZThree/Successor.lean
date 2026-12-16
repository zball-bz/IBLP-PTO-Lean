import ZThree.Universe

/-! The successor of a height is represented over the same old
class. A fresh final letter is disjoint from the entire old copy. -/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H : Height B}
    {x y z u v : M.R}

noncomputable section

def lift (B : Alphabet M) (x : M.R) := B.pair (B.numeral B.zero) x
def tip (B : Alphabet M) := B.pair (B.numeral B.one) (B.numeral B.zero)

theorem lift_inj : Function.Injective (lift B) := fun _ _ h => (B.pair_eq h).2

theorem tip_ne : tip B ≠ lift B x := fun e =>
  B.ar.succ_ne _ (B.numeral_inj (B.pair_eq e).1)

def New (H : Height B) (x : M.R) := x=tip B ∨ ∃ y, H.has y ∧ lift B y=x

def Next (H : Height B) (x y : M.R) :=
  ∃ i, H.has i ∧ lift B i=x ∧ (y=tip B ∨ ∃ j, H.has j ∧ lift B j=y ∧ H.lt i j)

theorem new_def (H : Height B) : Unary (M:=M) H.New := by
  intro X Γ x h
  refine (Simple.eqR h (Term.const _)).or (exR ?_)
  intro Y Δ π m y t
  exact (H.has_def t).and (B.pair_def (Term.const _) t (m.real h))

theorem next_def (H : Height B) : Binary (M:=M) H.Next := by
  intro X Γ x y h k
  refine exR ?_
  intro Y Δ π m i t
  refine (H.has_def t).and ((B.pair_def (Term.const _) t (m.real h)).and
    ((Simple.eqR (m.real k) (Term.const _)).or (exR ?_)))
  intro Z Θ ρ n j u
  exact (H.has_def u).and ((B.pair_def (Term.const _) u ((m.trans n).real k)).and
    (H.lt_def (n.real t) u))

theorem lift_below (a : H.has x) : H.Next (lift B x) (tip B) :=
  ⟨_,a,rfl,.inl rfl⟩

theorem from_tip (H : Height B) (x : M.R) : ¬ H.Next (tip B) x :=
  fun ⟨_,_,e,_⟩ => tip_ne e.symm

theorem lift_lt (a : H.has x) (b : H.has y) :
    H.Next (lift B x) (lift B y) ↔ H.lt x y := by
  refine ⟨?_,fun e => ⟨_,a,rfl,.inr ⟨_,b,rfl,e⟩⟩⟩
  rintro ⟨i,_,p,t|⟨j,_,q,l⟩⟩
  · exact (tip_ne t.symm).elim
  obtain rfl := lift_inj p
  obtain rfl := lift_inj q
  exact l

theorem next_linear (H : Height B) : Linear M H.New H.Next := by
  constructor
  · rintro _ (rfl|⟨x,h,rfl⟩)
    · exact from_tip H _
    exact fun e => H.irrefl _ h ((lift_lt h h).mp e)
  · rintro _ _ _ _ _ _ ⟨a,h,rfl,u|⟨b,m,rfl,l⟩⟩ k
    · subst_vars;exact (from_tip _ _ k).elim
    obtain ⟨c,n,f,w⟩ := k
    obtain rfl := lift_inj f
    refine ⟨_,h,rfl,w.imp_right ?_⟩
    rintro ⟨d,e,rfl,z⟩
    exact ⟨_,e,rfl,H.trans h m e l z⟩
  rintro _ _ (rfl|⟨x,h,rfl⟩) (rfl|⟨y,k,rfl⟩)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (lift_below k))
  · exact .inl (lift_below h)
  rw [lift_lt h k,lift_lt k h,lift_inj.eq_iff]
  exact H.tri h k

theorem next_wf (H : Height B) : InternalWF M H.New H.Next := by
  intro F e
  obtain ⟨G,s⟩ := unary_family B.low (P:=fun x => M.upper (lift B x) F)
    (fun t => ((Real.const _).pair B.toGround (real t)).elem (Term.const _))
  by_cases p : ∃ x, H.has x ∧ M.upper x G
  · obtain ⟨i,h,q,w⟩ := H.wf G p
    refine ⟨_,.inr ⟨_,h,rfl⟩,(s i).mp q,?_⟩
    rintro y _ ⟨j,hj,rfl,k⟩ m
    exact w j hj ((lift_lt hj h).mp ⟨j,hj,rfl,k⟩) ((s j).mpr m)
  obtain ⟨_,rfl|⟨a,v,rfl⟩,m⟩ := e
  · refine ⟨_,.inl rfl,m,?_⟩
    rintro _ _ ⟨a,u,rfl,_⟩ q
    exact p ⟨a,u,(s a).mpr q⟩
  exact (p ⟨_,v,(s _).mpr m⟩).elim

theorem successor (H : Height B) :
    ∃ T : Height B, (∀ x, T.has x ↔ H.New x) ∧ ∀ x y, T.lt x y ↔ H.Next x y := by
  refine make H.new_def H.next_def ?_ H.next_linear H.next_wf
  rintro _ (rfl|⟨x,a,rfl⟩)
  · exact B.c_pair (B.c_num _) (B.c_num _)
  exact B.c_pair (B.c_num _) (H.supported a)

def succ (H : Height B) := H.successor.choose

theorem succ_has (H : Height B) : ∀ x, H.succ.has x ↔ H.New x := H.successor.choose_spec.1
theorem succ_order (H : Height B) : ∀ x y, H.succ.lt x y ↔ H.Next x y := H.successor.choose_spec.2
theorem has_tip (H : Height B) : H.succ.has (tip B) := (H.succ_has _).mpr (.inl rfl)

end
#print axioms successor
end GapStudy.ThreeSort.Local.Height
