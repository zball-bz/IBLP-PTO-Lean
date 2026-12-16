import GapNext.WGraph

/-! The first missing chart is detected by a bounded predicate over the source.
Only the candidate window is searched, including when the ambient relation is ill-founded. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open BoundedDef Bare Bare.Reglue
open Windowed.Words (slot slot_lt slot_inj slot_member)
variable {b : Limit H}
    {S : Names.System (Index H 0) (Symbol H 0)} {P : ℕ → S.Obj → S.Obj → Prop}
    {C : Coding H P}
namespace Model
variable (M : Model H b S P) (q : HeadClock.Model.Query S C)
    (D : Copy C M.head) {i j : Slot H 0 b} {x y z : S.Obj}

theorem via_codes {Y : Type} {Γ : Set (Y → U)} {Δ : Set (Y → S.Obj)} {Q : Y → Prop}
    (v : ∀ f ∈ Δ, C.Computed Γ f) (a : Def P Δ Q) : Def V Γ Q := by
  obtain ⟨p,m,g,t,e⟩ := a
  have l (k) : C.Computed Γ (g k) := by
    rcases t k with s|⟨u,d⟩
    · exact v _ s
    rw [show g k = (fun _ => u) from funext d]
    exact Coding.Computed.const _ _
  exact (Coding.Computed.pure m.forget (fun x k => g k x) l).congr e

def Ready (i : Slot H 0 b) :=
  i.lead = zNum H ∨ ReadAt M.head (M.level i.high) (M.tag D i) (M.position i) (M.idx i)

include q in
theorem ready_def {Y : Type} {Γ : Set (Y → U)} (i : Y → Slot H 0 b)
    (h : Input H Γ (fun x => (i x).val)) :
    Def V Γ (fun x => M.Ready D (i x)) := by
  let Δ : Set (Y → S.Obj) := {fun x => M.level (i x).high,fun x => M.tag D (i x),
    fun x => M.position (i x),fun x => M.idx (i x)}
  have a : ∀ f ∈ Δ, C.Computed Γ f := by
    rintro f (e|e|e|e)
    · rw [e]; exact M.budget (i:=i) q h
    · rw [e]; exact D.num_read (i:=fun x => (i x).lead) h.first
    · rw [e]; exact M.base_read (i:=fun x => (i x).tail) q (h.rest (Fin.last 0))
    rw [e]; exact M.ord_query (i:=i) q h
  have test : Def V Γ (fun x => (i x).lead = zNum H) :=
    (Def.eq h.first (Term.const (zNum H).val)).congr fun _ => Subtype.val_inj
  apply test.or
  exact via_codes a (read_def M.head (.inl (by simp [Δ])) (.inl (by simp [Δ]))
    (.inl (by simp [Δ])) (.inl (by simp [Δ])))

theorem below_head (c : Live H b (blockEnd H 0)) (l : i.lead ≠ zNum H) :
    (⟨_,c⟩ : Slot H 0 b) ≤ i := by
  apply le_of_not_gt
  intro a
  obtain ⟨j,t⟩ := (before_end H _).mp (show i.val < blockEnd H 0 from a)
  exact l (congrArg (fun x : Index H 0 => (ofLex x).1) t)

include q D in
theorem room_before {c : Live H b (blockEnd H 0)}
    (e : M.level ⟨_,c⟩ = M.head.carrier) (l : i.lead ≠ zNum H) :
    RoomFor M.head (M.level i.low) := by
  have s := below_head c l
  have u : i < i.low := before_start H _
  refine ⟨(M.tower.step _).tr,?_,?_⟩
  · rw [←e]
    exact M.tower.nested _ _ (s.trans u.le)
  rw [←M.boundary_height q D c]
  exact M.number_at (s.trans_lt u)

#print axioms ready_def
end Model
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

