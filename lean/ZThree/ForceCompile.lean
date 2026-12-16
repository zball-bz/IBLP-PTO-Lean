import ZThree.ForceFrame

/-!
Compilation of the self-referential rank equation and of extra
request predicates. The proof of representability is uniform in
the previous query, stage, and slot. Its single compiled query
can therefore be put into its own recursion without inspecting
the current or any later cell.
-/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K B : Space D} {P G p x y i : Obj D} {φ ψ : Query}

structure Task (W : Scope D) (K : Space D) (P G : Obj D) where
  s : Frame W K P G
  x : Obj D
  named : Inside s.stage x

structure Offer (W : Scope D) (K : Space D) (P G : Obj D) extends Task W K P G where
  y : Obj D
  provided : Inside s.stage y

def task (W : Scope D) (K : Space D) (P G : Obj D) : Context W K P G where
  domain := Task W K P G
  keys := Fin 2
  site z := z.s.toFocus
  read z j := inputs z.s.slot z.x j.val
  inside z j := by unfold inputs;split_ifs;exact z.s.slot_inside;exact z.named

def offer (W : Scope D) (K : Space D) (P G : Obj D) : Context W K P G where
  domain := Offer W K P G
  keys := Fin 3
  site z := z.s.toFocus
  read z j := values z.s.slot z.x z.y j.val
  inside z j := by unfold values;split_ifs;exact z.s.slot_inside;exact z.named;exact z.provided

abbrev Trial (D : Basis M) := Query → Space D → Obj D → Obj D → Obj D → Prop
abbrev DemandAt (D : Basis M) := Query → Space D → Obj D → Obj D → Obj D → Obj D → Prop

def Written (W : Scope D) (K : Space D) (P G : Obj D) (R : Trial D) :=
  ∀ {Γ : Context W K P G} (s : Γ.domain → Frame W K P G),
    Indexed Γ s → Mark Γ (fun z => (s z).slot) →
    ∀ x, Mark Γ x → Represents Γ
      (fun z => R (s z).stamp (s z).stage (s z).slot (x z))

def WrittenAsk (W : Scope D) (K : Space D) (P G : Obj D) (R : DemandAt D) :=
  ∀ {Γ : Context W K P G} (s : Γ.domain → Frame W K P G),
    Indexed Γ s → Mark Γ (fun z => (s z).slot) →
    ∀ x y, Mark Γ x → Mark Γ y → Represents Γ
      (fun z => R (s z).stamp (s z).stage (s z).slot (x z) (y z))

def Solves (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query) (R : Trial D) :=
  ∀ ⦃B : Space D⦄ ⦃i x p⦄, W.has (ordinal B) → Here i → Inside B x → mem p P →
    Position W K (ordinal B) p →
    (Gamma W K P G φ (ordinal B) i x p ↔ R φ B i x p)

def Responds (W : Scope D) (K : Space D) (P G : Obj D) (ψ : Query) (R : DemandAt D) :=
  ∀ (φ : Query) ⦃B : Space D⦄ ⦃i x y p⦄, W.has (ordinal B) → Here i →
    Inside B x → Inside B y → mem p P → Position W K (ordinal B) p →
    (Ask W K P G φ ψ (ordinal B) i x y p ↔ R φ B i x y p)

theorem admit_position (H : Gauge W K P G) (t : Position W K (ordinal B) p) :
    Limit B ∧ counts D < B := by
  have a : Admits (ordinal B) := t.elim (FixedPos.allowed H.force.data.toWorking) fun u => u.2.1
  exact ⟨(limit_iff _).mp a.1,ordinal_lt.mp a.2⟩

theorem Written.realize {R : Trial D} (e : Written W K P G R) (H : Gauge W K P G) :
    ∃ φ, Solves W K P G φ R := by
  have u := e (Γ:=task W K P G) Task.s (fun _ => rfl)
    ⟨(0 : Fin 2),fun _ => rfl⟩ Task.x ⟨(1 : Fin 2),fun _ => rfl⟩
  obtain ⟨θ,q⟩ := u
  refine ⟨θ.compile Fin.val 2,?_⟩
  intro B i x p a k v m t
  obtain ⟨l,b⟩ := admit_position H t
  obtain ⟨s,rfl,rfl,f⟩ := Frame.obtain_frame H a l b k (θ.compile Fin.val 2)
  rw [←f,s.runs,and_iff_right v,and_iff_right (show s.valid p from ⟨m,t⟩)]
  conv => lhs;rw [f]
  exact (θ.compile_eval _ _ _ Fin.val 2 (fun j => j.isLt) _ _).trans
    (q ⟨s,x,v⟩ _ ⟨m,t⟩)

theorem WrittenAsk.realize {R : DemandAt D} (e : WrittenAsk W K P G R) (H : Gauge W K P G) :
    ∃ ψ, Responds W K P G ψ R := by
  have u := e (Γ:=offer W K P G) (fun u => u.s) (fun _ => rfl)
    ⟨(0 : Fin 3),fun _ => rfl⟩ (fun u => u.x) Offer.y ⟨(1 : Fin 3),fun _ => rfl⟩ ⟨(2 : Fin 3),fun _ => rfl⟩
  obtain ⟨θ,q⟩ := u
  refine ⟨θ.compile Fin.val 3,?_⟩
  intro φ B i x y p a k v w m t
  obtain ⟨l,b⟩ := admit_position H t
  obtain ⟨s,rfl,rfl,rfl⟩ := Frame.obtain_frame H a l b k φ
  rw [s.asks]
  exact (θ.compile_eval _ _ _ Fin.val 3 (fun j => j.isLt) _ _).trans
    (q ⟨⟨s,x,v⟩,y,w⟩ _ ⟨m,t⟩)

#print axioms Written.realize
#print axioms WrittenAsk.realize
end GapStudy.ThreeSort.Local.Obj.Engine
