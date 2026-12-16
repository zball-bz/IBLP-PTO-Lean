/-
Adapted from OneYTruth/BareGap/Height.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WHistories

/-! Old ordinals correspond exactly to addresses in the first block. The boundary is the old height. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open BoundedDef EarlyTable
namespace Model
variable (M : Model H b S P) {C : Coding H P}

theorem base_read (q : HeadClock.Model.Query S C) {Z : Type} {Δ : Set (Z → U)} {i : Z → O H}
    (t : Term Δ (fun z => digit H (i z))) :
    C.Computed Δ (fun z => M.idx (M.base (i z))) := by
  apply M.ord_query (i:=fun z => M.base (i z)) q
  refine ⟨Term.const _,?_⟩
  intro j
  by_cases h : j = Fin.last k
  · simp only [base,baseDigit,setLast,ofLex_toLex,if_pos h]
    exact t
  simp only [base,baseDigit,setLast,ofLex_toLex,if_neg h]
  exact Term.const _

theorem agree (q : HeadClock.Model.Query S C) (D : Copy C M.head) (i : O H) :
    M.idx (M.base i) = (D.e (obj H i)).val := by
  let Q := fun x => M.idx (M.base x) ≠ (D.e (obj H x)).val
  have d : Def V {digit H} Q :=
    ((M.base_read q (Δ := {digit H}) (i := id) (.inl rfl)).eq (D.read (obj H) (.inl rfl))).neg
  by_contra h
  obtain ⟨x,n,b⟩ := choose_min H (digit_bound H) d ⟨i,h⟩
  have prev (y) (l : y < x) : M.idx (M.base y) = (D.e (obj H y)).val :=
    not_not.mp (b _ l)
  apply n
  apply Canonical.ext M.head
  intro z
  rw [M.below]
  constructor
  · rintro ⟨j,m,rfl⟩
    obtain ⟨y,l,a⟩ := base_below H (show j.val < baseDigit H k x from m)
    have z : j = M.base y := Subtype.ext a
    subst j
    rw [prev y l]
    exact (D.mem _ _).mp l
  intro m
  obtain ⟨u,v⟩ := D.e.surjective ⟨z,M.head.closed (D.e (obj H x)).property m⟩
  have e : (D.e u).val = z := congrArg Subtype.val v
  subst z
  obtain ⟨y,l,rfl⟩ := (old_mem H _ _).mp ((D.mem u _).mpr m)
  exact ⟨M.base y,base_lt H k l,prev _ l⟩

theorem heights_iff (q : HeadClock.Model.Query S C) (D : Copy C M.head) (z : S.Obj) :
    Mem P z M.head.height ↔ ∃ i, M.idx (M.base i) = z := by
  have m : Matrix false (Thin.Index.ordinal 0) := Thin.Index.Pure.ordinal_matrix 0
  have t (a : Old V) : Mem V a.val H.height ↔ Mem P (D.e a).val M.head.height := by
    rw [H.height_iff,M.head.height_iff]
    exact (Thin.Index.ordinal_real 0).symm.trans
      ((equivalent m D.e D.mem (fun _ => a)).trans (Thin.Index.ordinal_real 0))
  constructor
  · intro h
    let w : Old P := ⟨z,((M.head.ordinals _).mp h).1⟩
    obtain ⟨x,e⟩ := D.e.surjective w
    have a : Mem V x.val H.height := (t x).mpr (e.symm ▸ (show Mem P w.val M.head.height from h))
    exact ⟨asOrd H x ((H.height_iff x).mp a),(M.agree q D _).trans (congrArg Subtype.val e)⟩
  rintro ⟨i,rfl⟩
  rw [M.agree q D]
  exact (t _).mp i.property


theorem boundary_height (q : HeadClock.Model.Query S C) (D : Copy C M.head)
    (cut : Live H b (blockEnd H k)) : M.idx ⟨_,cut⟩ = M.head.height := by
  apply Canonical.ext M.head
  intro z
  rw [M.heights_iff q D,M.below]
  constructor
  · rintro ⟨j,l,rfl⟩
    obtain ⟨x,e⟩ := (before_end H j.val).mp l
    exact ⟨x,congrArg M.idx (Subtype.ext e.symm)⟩
  rintro ⟨x,rfl⟩
  exact ⟨M.base x,early_lt H k x,rfl⟩

#print axioms boundary_height
end Model

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

