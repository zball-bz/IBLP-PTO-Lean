import Carry.Glue

/-!
Coherent labeled stages for mixed windows. The stable-name bookkeeping
follows OneY.PairPTO.SparseEmbedding, Phyrion1343/WO-PTO-Lean,
e198ad45ffc3c8cc697eee354471cd58da20998b (Apache-2.0).
-/
namespace OneY.PairPTO.Window.Model
open Ordinal
variable {r H : ℕ} {X : Type} {L : X → X → Prop}
variable (A : Model r H X L)

structure Label (t : ℕ) where
  f : ℕ → X
  valid : Carries A (stage r H t).M (stage r H t).width f

variable {A}

def Label.atName {t : ℕ} (l : Label A t) (x : ℕ) := l.f ((stage r H t).pos x)

theorem Label.next {t : ℕ} (l : Label A t) :
    ∃ b : Label A (t+1), ∀ x, x<(stage r H t).width → b.atName x=l.atName x := by
  let S := stage r H t
  let a := active r H t
  by_cases ok : S.Edge a.k a.p a.c a.u
  · have allow := permitted rfl ok
    have right := stage_fire rfl ok
    obtain ⟨g,up,same⟩ := extend l.valid S.valid allow.1 ok.2.2.1.2.2
      (S.slot ok.2.2.1.2.1) ⟨ok.1,allow.2⟩ ok.2.2.2
    refine ⟨⟨g,by rw [right];exact up⟩,?_⟩
    intro x h
    change g ((stage r H (t+1)).pos x) = l.f (S.pos x)
    rw [right,S.pos_old _ ok h,same]
  · have unchanged : stage r H (t+1) = S := by
      rw [stage_succ,Source.Stage.next,dif_neg ok]
    refine ⟨⟨l.f,by rw [unchanged];exact l.valid⟩,?_⟩
    intro x _
    change l.f ((stage r H (t+1)).pos x) = _
    rw [unchanged];rfl

variable (A)
noncomputable def labels : (t : ℕ) → Label A t
  | 0 => ⟨A.init,initial A⟩
  | t+1 => Classical.choose (labels t).next

theorem stable {s t x : ℕ} (le : s≤t) (hx : x<(stage r H s).width) :
    (labels A t).atName x = (labels A s).atName x := by
  induction le with
  | refl => rfl
  | @step u h ih =>
    have a := Classical.choose_spec (labels A u).next x (hx.trans_le (width_mono h))
    exact a.trans ih

noncomputable def embed (x : Point r H) : X :=
  (labels A (Classical.choose x.born)).atName x.name

theorem at_stage {x : Point r H} {t : ℕ} (h : x.Alive t) :
    embed A x = (labels A t).atName x.name := by
  unfold embed
  rcases le_total (Classical.choose x.born) t with l|l
  · exact (stable A l (Classical.choose_spec x.born)).symm
  exact stable A l h

theorem moves {x y : Point r H} (h : lt x y) : L (embed A x) (embed A y) := by
  obtain ⟨t,h⟩ := h
  rw [at_stage A (x:=x) (t:=t) h.1,at_stage A (x:=y) (t:=t) h.2.1]
  exact (labels A t).valid.sorted h.2.2 ((stage r H t).slot h.2.1)

theorem facts {p x y : Point r H} {i : ℕ} (h : Use i p x y) :
    A.edge i (embed A p) (embed A x) (embed A y) := by
  obtain ⟨⟨t,k,u,d,e⟩,f,v⟩ := h
  rw [at_stage A (x:=p) (t:=t) u,at_stage A (x:=x) (t:=t) d.1,
      at_stage A (x:=y) (t:=t) d.2.1]
  exact (labels A t).valid.reads ⟨k,v.imp_right (is_pin u).mpr⟩
    (le_of_not_gt fun l => not_lt_of_ge f ((is_pin d.1).mp l)) d.2.2
    ((stage r H t).slot d.2.1) e

theorem embed_left : embed A (left r H) = A.init H := by
  rw [at_stage A (t:=0) (by change H<H+2;omega)]
  rfl

theorem embed_right : embed A (right r H) = A.init (H+1) := by
  rw [at_stage A (t:=0) (by change H+1<H+2;omega)]
  rfl

variable [IsWellOrder X L]

theorem faithful {x y : Point r H} : L (embed A x) (embed A y) ↔ lt x y := by
  refine ⟨fun h => ?_,moves A⟩
  rcases lt_total x y with w | rfl | w
  · exact w
  · exact False.elim ((IsWellFounded.wf (r:=L)).asymmetric _ _ h h)
  exact False.elim ((IsWellFounded.wf (r:=L)).asymmetric _ _ h (moves A w))

theorem unique : Function.Injective (embed A) := by
  intro x y e
  rcases lt_total x y with w | d | w
  · have g := moves A w
    rw [e] at g
    exact False.elim ((IsWellFounded.wf (r:=L)).asymmetric _ _ g g)
  · exact d
  have g := moves A w
  rw [e] at g
  exact False.elim ((IsWellFounded.wf (r:=L)).asymmetric _ _ g g)

include A in
theorem minimal : orderType r H ≤ Ordinal.type L := by
  let e : (@lt r H) ↪r L := ⟨⟨embed A,unique A⟩,faithful A⟩
  exact e.ordinal_type_le

#print axioms minimal
#print axioms facts
end OneY.PairPTO.Window.Model
