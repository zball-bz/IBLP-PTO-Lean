/-
Adapted from OneYTruth/BareGap/Interior.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WInterval

/-! Interpret each standard formula at an address strictly below the end. Reconstruct the old head and its height at the first interior cut. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open Parse Truth Presented
variable {p : Formula}
namespace Local
variable (B : Local H b S P) (live : Live H b i)
include B live

theorem make (l : i < j) (ne : (S.level i).Nonempty) :
    ∃ y ∈ S.level j, Shows P y (S.level i) := by
  obtain ⟨x,m⟩ := ne
  obtain ⟨y,h,d⟩ := B.define live l (.eq 0 0) (fun _ => ⟨x,m⟩)
  refine ⟨_,h,fun z => ?_⟩
  rw [B.member,d]
  exact ⟨fun ⟨u,e,_⟩ => e ▸ u.property,fun t => ⟨⟨z,t⟩,rfl,rfl⟩⟩

theorem restricted (l : i < j) (d : Set S.Obj) (eq : d = S.level i) (m : Matrix false p)
    (σ : ℕ → d) :
    ∃ y ∈ S.level j, ∀ x, Mem P x y ↔ ∃ z : d, z.val = x ∧
      EdgeCode.Sat (fun n u v => P n u.val v.val) p (update σ 0 z) := by
  subst d
  obtain ⟨y,h,t⟩ := B.define live l m σ
  refine ⟨_,h,fun z => ?_⟩
  rw [B.member,t]
  refine exists_congr fun x => and_congr Iff.rfl (membership_congr m ?_ _)
  funext a b
  exact (congrFun (congrFun B.member a.val) b.val).symm

variable {a b : S.Obj}

theorem parameter (l : i < j) (s : Shows P a (S.level i)) (t : Shows P b (S.level j))
    (m : Matrix false p) (σ : ℕ → Inside P a)
    (env : Inside P a → ℕ → Inside P a) (f : ℕ → ℕ) (small : ∀ j, f j < 10)
    (e : ∀ x j, env x j = update σ 0 x (f j)) :
    ∃ g, Mem P g b ∧ ∀ z, Mem P z g ↔
      ∃ x : Inside P a, x.val = z ∧ EdgeCode.Sat (inner P a) p (env x) := by
  obtain ⟨q,n,r⟩ := rename m f 10 small
  obtain ⟨g,h,d⟩ := restricted B live l {x | Mem P x a} (Set.ext s) n σ
  refine ⟨g,(t _).mpr h,fun z => (d z).trans ?_⟩
  exact exists_congr fun x => and_congr Iff.rfl
    (r.transfer (fun j _ => e x j) (fun _ _ => rfl)).symm

theorem step (l : i < j) (s : Shows P a (S.level i)) (t : Shows P b (S.level j)) :
    Step P a b := by
  refine ⟨?_,?_,?_⟩
  · intro x h y m
    rw [B.member] at m
    exact (s _).mpr (S.transitive m ((s _).mp h))
  · intro u q m
    refine parameter B live l s t m (fun _ => u) (fun x => singletonEnv x u)
      (fun n => if n = 8 then 8 else 0) (by intro n; split <;> decide) ?_
    intro x n
    by_cases e : n = 8 <;> simp [singletonEnv,e]
  · intro u v q m
    refine parameter B live l s t m (update (fun _ => u) 9 v) (fun x => twoEnv x u v)
      (fun n => if n = 9 then 9 else if n = 8 then 8 else 0)
      (by intro n; split_ifs <;> decide) ?_
    intro x n
    by_cases e : n = 9 <;> by_cases r : n = 8 <;> simp [twoEnv,singletonEnv,e,r]

end Local

structure Model (H : HeadData V) (b : Limit H) {k : ℕ} {X : Type}
    (S : Names.System (Index H k) X) (P : ℕ → S.Obj → S.Obj → Prop) where
  rows : Local H b S P
  head : HeadData P
  seed : ∃ x, S.stage x = beginIndex H k

namespace Interior
open EarlyTable BoundedDef
variable {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))
    (cut : Live H b (blockEnd H k))

include T cut
theorem boundary (D : Local H b S P) :
    ∃ a b, (∀ z, S.mem z a ↔ ∃ x, view vl S x = z) ∧
      (∀ z, S.mem z b ↔ S.mem z a ∧ Head.Ord P z) := by
  let i := blockEnd H k
  have ne : (S.level i).Nonempty := ⟨_,T.contains vl (NatPlus.wObj H)⟩
  have l := advance_gt H i
  obtain ⟨a,_,s⟩ := D.make cut l ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,_,r⟩ := D.define cut l (Thin.Index.Pure.ordinal_matrix 0) (fun _ => ⟨x,hx⟩)
  have eq (z) : S.mem z a ↔ ∃ x, view vl S x = z := by
    rw [← D.member,s,T.cut_level vl]
  have full (y : S.level i) :
      NotationAt.holds S i (update (fun _ => ⟨x,hx⟩) 0 y) (Thin.Index.ordinal 0) ↔
        Head.Ord P y.val := by
    rw [NotationAt.holds,Thin.Index.ordinal_real,update_self]
    have trans (u : S.level i) :
        Head.Trans (signed S i) u ↔ Head.Trans P u.val := by
      unfold Head.Trans
      rw [D.member]
      exact ⟨fun t z m v n => t ⟨_,S.transitive m u.property⟩ m ⟨_,S.transitive n
        (S.transitive m u.property)⟩ n,fun t z m v n => t _ m _ n⟩
    refine and_congr (trans _) ?_
    constructor
    · intro p z m
      rw [D.member] at m
      exact (trans ⟨_,S.transitive m y.property⟩).mp (p _ m)
    intro p z m
    apply (trans z).mpr
    apply p
    rw [D.member]
    exact m
  refine ⟨a,b,eq,fun y => ?_⟩
  rw [r,show S.mem y a ↔ y ∈ S.level i from by rw [← D.member,s]]
  exact ⟨fun ⟨z,h,u⟩ => h ▸ And.intro z.property ((full z).mp u),
    fun ⟨v,t⟩ => ⟨⟨y,v⟩,rfl,(full _).mpr t⟩⟩


theorem new_model (d : EarlyRead S C) (r : Local H b S P) :
    ∃ (P' : ℕ → S.Obj → S.Obj → Prop) (e : Mem P = Mem P') (M : Model H b S P')
      (D : Copy (C.retag e) M.head), ∀ x, (D.e x).val = view vl S x := by
  obtain ⟨a,height,old,ord⟩ := boundary T vl cut r
  have m := r.member
  let w := view vl S (NatPlus.wObj H)
  let Q := EarlyTable.tag S a height w
  have same : Mem Q = S.mem := rfl
  have e : Mem P = Mem Q := m
  have marked : ∀ z, Q 9 z z ↔ ∃ x, view vl S x = z := old
  obtain ⟨u,t,mem,read⟩ := T.lift_copy vl (C:=C.retag e) d same marked
  let D : Local H b S Q := ⟨same,r.zero,r.cover,r.define,r.least⟩
  have ind : Head.Omega Q w := T.least_omega vl (C:=C.retag e) d same
  have inf : Valid Q (fun _ => True) infinityAx := fun _ _ _ =>
    ⟨w,(Head.inductive_real 0 (by decide) (by decide)).mpr (by rw [update_self]; exact ind.1)⟩
  have tr : Head.Trans Q a := by
    intro x l y r
    obtain ⟨z,rfl⟩ := (old _).mp l
    exact (old _).mpr (T.early_down vl r)
  have h : ∀ z, Mem Q z height ↔ Q 9 z z ∧ Head.Ord Q z := by
    intro z
    unfold Head.Ord Head.Trans
    rw [← e]
    exact (congrFun (congrFun m z) height).to_iff.trans (ord z)
  let G : HeadData Q := {
    base := fun _ p => D.outer_axioms inf p
    carrier := a, height := height, omega := w
    nameA := fun _ => Iff.rfl
    nameHeight := fun _ => Iff.rfl
    nameOmega := fun _ => Iff.rfl
    old := fun _ => Iff.rfl
    trans := tr
    least := ind
    numbers := fun _ => Iff.rfl
    shared := (old _).mpr ⟨_,rfl⟩
    ordinals := h
    model := iso_head u mem H.model }
  have seed : ∃ x, S.stage x = beginIndex H k := by
    rw [T.stage]
    exact ⟨(beginIndex H k,NatPlus.wObj H),rfl⟩
  exact ⟨Q,e,⟨D,G,seed⟩,⟨u,mem,read⟩,t⟩


end Interior
#print axioms Local.step
#print axioms Interior.new_model

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

