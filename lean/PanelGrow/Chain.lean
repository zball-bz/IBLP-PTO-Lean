import PanelGrow.Iteration

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Read an internally finite row interval directly from the
larger raw diagram. The step function uses only the current
board and one row of that diagram. -/
open Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

def forward (A : World) (X s : A.N) := shortStep A s (row A X (nxt A s))
theorem forward_def : DefBinary forward :=
  fun _ _ _ a b => shortStep_def b (row_def a (nxt_def b))

abbrev chain := Iteration.iterate forward_def
abbrev laterRow (A : World) (s X i : A.N) := row A X (nxt A s+i)
abbrev Scene (A : World) (s X n : A.N) := initial A (raw A s) X ∧
  size A (raw A s)+n≤size A X ∧ Reach A X
theorem chain_def {Γ : Context} {s x i : Value Γ} (a : Term Γ s) (b : Term Γ x)
    (c : Term Γ i) : Term Γ (fun A w => chain A (s A w) (x A w) (i A w)) :=
  Iteration.term forward_def a b c
theorem laterRow_def {Γ : Context} {s x i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ i) :
    Term Γ (fun A ctx => laterRow A (s A ctx) (x A ctx) (i A ctx)) := by
  unfold laterRow
  route_form

theorem Scene_def {Γ : Context} {s x n : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ n) :
    Def Γ (fun A ctx => Scene A (s A ctx) (x A ctx) (n A ctx)) := by
  unfold Scene
  route_form


theorem chain_zero (A : World) (s x : A.N) : chain A s x 0=s :=
  Iteration.first forward_def A s x
theorem chain_next (A : World) (s x n : A.N) : chain A s x (n+1)=
    shortStep A (chain A s x n) (row A x (nxt A (chain A s x n))) :=
  Iteration.next forward_def A s x n

theorem one_step_raw (A : World) : ∀ X y, initial A y X → size A y<size A X →
    append A y (row A X (size A y+1))=take A X (size A y+1) := by
  apply Arith.transfer (P:=fun A => ∀ X y, initial A y X → size A y<size A X →
    append A y (row A X (size A y+1))=take A X (size A y+1))
  · route_form
  intro X y g h
  have a := initial_std g
  have v := List.prefix_iff_eq_take.mp a
  rw [lt_std,size_std,size_std] at h
  rw [append_std,take_std,row_std,rowCode,add_std,size_std,read_code]
  apply congrArg encode
  erw [List.take_succ_eq_append_getElem h]
  congr 1
  unfold IBLP.line
  erw [Nat.add_sub_cancel,List.getElem?_eq_getElem h,Option.getD_some]

theorem normalize_append (A : World) : ∀ x r, normalize A (append A x r)=append A x r := by
  apply Arith.transfer (P:=fun A => ∀ x r, normalize A (append A x r)=append A x r)
  · route_form
  intro x r;rw [norm_std,append_std,History.diagram_encode]

theorem literal_at (A : World) : ∀ x i, Literal A (row A x i) := by
  apply Arith.transfer (P:=fun A => ∀ x i, Literal A (row A x i))
  · route_form
  intro x i;rw [Literal,row_std,rowCode,writeLine_std,read_code]

theorem take_size (A : World) : ∀ x, normalize A x=x → take A x (size A x)=x := by
  apply Arith.transfer (P:=fun A => ∀ x, normalize A x=x → take A x (size A x)=x)
  · route_form
  intro x h;rw [take_std,size_std,List.take_length];rwa [norm_std] at h


theorem loose_write (h : normalize A (raw A s)=raw A s) (r : A.N) :
    Written A s (pile A s r) (slot A s (pivot A r)) 0
      (activeBit A s (center A r)) (center A r) (shortStep A s r) :=
  put_entry (initial_append A _ _ h) (append_size ..).ge _ _ _ _

theorem stepData (h : normalize A (raw A s)=raw A s) (r : A.N) :
    normalize A (raw A (shortStep A s r))=raw A (shortStep A s r) ∧
    size A (raw A (shortStep A s r))=nxt A s := by
  rw [(loose_write h r).rows]
  exact ⟨normalize_append ..,append_size ..⟩

theorem chain_data (A : World) (s x i : A.N) :
    normalize A (raw A s)=raw A s →
      normalize A (raw A (chain A s x i))=raw A (chain A s x i) ∧
      size A (raw A (chain A s x i))=size A (raw A s)+i := by
  refine strong2 (F:=fun A s x i => normalize A (raw A s)=raw A s →
      normalize A (raw A (chain A s x i))=raw A (chain A s x i) ∧
      size A (raw A (chain A s x i))=size A (raw A s)+i)
    (by intros;route_form) A s x ?_ i
  intro i ih h
  rcases zero_or_next i with rfl|⟨j,rfl⟩
  · rw [chain_zero,add_zero];exact ⟨h,rfl⟩
  obtain ⟨d,t⟩ := ih j (succ_gt _) h
  rw [←add_one,chain_next,←add_assoc]
  have q := stepData d (row A x (nxt A (chain A s x j)))
  exact ⟨q.1,q.2.trans (congrArg (·+1) t)⟩


#print axioms chain_data
#print axioms chain_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
