import PanelOne.Supply

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable History IBLP.WF030
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem pair_pr : Primrec₂ (fun i j => encode (IBLP.WF030.two i j)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.mk (Primrec.const 1)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd
      (Primrec.const []))) (Primrec.const [])))
theorem triple_pr : Primrec₂ (fun i (j : ℕ) => encode (IBLP.WF030.three i j.unpair.1 j.unpair.2)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.mk (Primrec.const 1)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.list_cons.comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const []))))
        (Primrec.const [])))

abbrev two := lift₂ pair_pr.to_comp
abbrev three (A : World) (x y z : A.N) := lift₂ triple_pr.to_comp A x (A.raw.pair y z)
theorem two_def : DefBinary two := lift₂_def _
theorem three_def {Γ : Context} {x y z : Value Γ} (a : Term Γ x) (b : Term Γ y) (c : Term Γ z) :
    Term Γ (fun A w => three A (x A w) (y A w) (z A w)) := lift₂_def _ a (b.pair c)

@[simp] theorem two_std (i j : ℕ) : two genuine i j=encode (IBLP.WF030.two i j) :=
  eval_lift₂ _ _ _
@[simp] theorem three_std (i j k : ℕ) : three genuine i j k=encode (IBLP.WF030.three i j k) := by
  rw [three,pair_std,eval_lift₂,Nat.unpair_pair]

theorem two_read (A : World) : ∀ x y, Literal A (two A x y) ∧
    pivot A (two A x y)=x ∧ minPt A (two A x y)=x ∧ father A (two A x y)=x ∧
    count A (two A x y)=1 := by
  apply Arith.transfer (P:=fun A => ∀ x y, Literal A (two A x y) ∧
    pivot A (two A x y)=x ∧ minPt A (two A x y)=x ∧ father A (two A x y)=x ∧
    count A (two A x y)=1)
  · route_form
  intro x y
  rw [two_std,Literal,writeLine_std,read_code,pivot,minPt,father,count,
    eval_lift,eval_lift,eval_lift,eval_lift,read_code]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem three_read (A : World) : ∀ x y z, Literal A (three A x y z) ∧
    pivot A (three A x y z)=y ∧ minPt A (three A x y z)=x ∧ father A (three A x y z)=y ∧
    count A (three A x y z)=1+1 ∧ (x<y → CanSend A (three A x y z) x) := by
  apply Arith.transfer (P:=fun A => ∀ x y z, Literal A (three A x y z) ∧
    pivot A (three A x y z)=y ∧ minPt A (three A x y z)=x ∧ father A (three A x y z)=y ∧
    count A (three A x y z)=1+1 ∧ (x<y → CanSend A (three A x y z) x))
  · route_form
  intro x y z
  rw [three_std,Literal,writeLine_std,read_code,pivot,minPt,father,count,
    eval_lift,eval_lift,eval_lift,eval_lift,read_code,add_std,canSend_std]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ => List.mem_cons_self⟩


def mate (A : World) (s r i : A.N) := change A (block A s r 0) i
theorem mate_def {Γ : Context} {s r i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ i) :
    Term Γ (fun A ctx => mate A (s A ctx) (r A ctx) (i A ctx)) := by
  unfold mate
  route_form

@[simp] theorem mate_std (s r i : ℕ) : mate genuine s r i=
    (readLine r).ap ((History.diagram (raw genuine s)).length+1) i := by
  rw [mate,change_std,block_std,IBLP.shiftPt]
  change (IBLP.active (_++[_])).ap ((_++[_]).length) _=_
  rw [lastLine,List.length_append,List.length_singleton]
theorem mate_three (A : World) : ∀ s i j, i<j →
    mate A s (three A i j (nxt A s)) i=j := by
  apply Arith.transfer (P:=fun A => ∀ s i j, i<j →
    mate A s (three A i j (nxt A s)) i=j)
  · route_form
  intro s i j h
  rw [lt_std] at h
  rw [mate_std,three_std,read_code,nxt,add_std,size_std]
  exact IBLP.WF030.three.mateEq h _

#print axioms three_read
#print axioms mate_three

end
end GapStudy.ThreeSort.Local.Arith.Moves
