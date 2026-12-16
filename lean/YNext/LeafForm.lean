import PanelOne.Side
import PanelTack.Empty

namespace GapStudy.ThreeSort.Local.Arith.Moves.Siblings
open OneY.PairPTO.ACA
noncomputable section
variable {A : World} {s t u v w x y z i j k a p b r l n m : A.N} {d : ℕ}

/-! The short middle control with one moving interior point and a
fixed two-level source. All four genuine entries are retained. -/
open Encodable History IBLP.WF030

def physical (a p h v : ℕ) : IBLP.Line := ⟨2,[a,p,h,v],[]⟩
theorem leaf_pr : Primrec₂ (fun i j : ℕ =>
    encode (physical i.unpair.1 i.unpair.2 j.unpair.1 j.unpair.2)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.mk (Primrec.const 2)
    (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
            (Primrec.const []))))) (Primrec.const [])))

abbrev leaf (A : World) (a p h v : A.N) :=
  lift₂ leaf_pr.to_comp A (A.raw.pair a p) (A.raw.pair h v)
theorem leaf_def {Γ : Context} {x y z w : Value Γ}
    (a : Term Γ x) (b : Term Γ y) (c : Term Γ z) (d : Term Γ w) :
    Term Γ (fun A u => leaf A (x A u) (y A u) (z A u) (w A u)) :=
  lift₂_def _ (a.pair b) (c.pair d)

@[simp] theorem leaf_std (i j k l : ℕ) :
    leaf genuine i j k l=encode (physical i j k l) := by
  rw [leaf,pair_std,pair_std,eval_lift₂,Nat.unpair_pair,Nat.unpair_pair]

theorem leaf_read (A : World) : ∀ a p h v, Literal A (leaf A a p h v) ∧
    pivot A (leaf A a p h v)=p ∧ minPt A (leaf A a p h v)=a ∧
    father A (leaf A a p h v)=h ∧ CanSend A (leaf A a p h v) a := by
  apply Arith.transfer (P:=fun A => ∀ a p h v, Literal A (leaf A a p h v) ∧
    pivot A (leaf A a p h v)=p ∧ minPt A (leaf A a p h v)=a ∧
    father A (leaf A a p h v)=h ∧ CanSend A (leaf A a p h v) a)
  · route_form
  intro a p h v
  rw [leaf_std,Literal,writeLine_std,read_code,pivot,minPt,father,
    eval_lift,eval_lift,eval_lift,read_code,canSend_std]
  exact ⟨rfl,rfl,rfl,rfl,fun _ _ => List.mem_cons_self⟩

theorem leaf_member (A : World) : ∀ i x y z w,
    occurs A i (pts A (leaf A x y z w)) ↔ i=x ∨ i=y ∨ i=z ∨ i=w := by
  apply Arith.transfer (P:=fun A => ∀ i x y z w,
    occurs A i (pts A (leaf A x y z w)) ↔ i=x ∨ i=y ∨ i=z ∨ i=w)
  · route_form
  intro i x y z w
  rw [occurs_std,leaf_std,pts,eval_lift,read_code,read_nums]
  simp [physical]

theorem mate_leaf (A : World) : ∀ s a p h v, a<p → mate A s (leaf A a p h v) a=h := by
  apply Arith.transfer (P:=fun A => ∀ s a p h v, a<p → mate A s (leaf A a p h v) a=h)
  · route_form
  intro s a p h v l
  rw [lt_std] at l
  rw [mate_std,leaf_std,read_code,IBLP.Line.ap,
    show (physical a p h v).minPt = a from rfl,
    show (physical a p h v).pivot = p from rfl,if_neg (show ¬a<a from lt_irrefl _),
    if_neg l.not_ge]
  simp [physical,IBLP.Line.atN]

#print axioms leaf_read
#print axioms mate_leaf
end
end GapStudy.ThreeSort.Local.Arith.Moves.Siblings
