import PanelCut.Back

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Appending a single physical row and taking a specified genuine
block. The original index 1 uses just the first row of that block. -/
open Encodable History IBLP IBLP.WF030
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem append_pr : Primrec₂ (fun x r => encode (History.diagram x++[readLine r])) :=
  Primrec₂.mk (Primrec.encode.comp (Primrec.list_append.comp (diagram_pr.comp Primrec.fst)
    (Primrec.list_cons.comp (readLine_pr.comp Primrec.snd) (Primrec.const []))))
abbrev append := lift₂ append_pr.to_comp
abbrev writeLine := lift (Primrec.encode.comp readLine_pr).to_comp
abbrev lineCodeOf (r : IBLP.Line) (A : World) := number A (encode r)
abbrev Literal (A : World) (r : A.N) := writeLine A r=r
abbrev nxt (A : World) (s : A.N) := size A (raw A s)+1
abbrev block (A : World) (s r n : A.N) := A.raw.pair (append A (raw A s) r) n

theorem append_def : DefBinary append := lift₂_def _
theorem writeLine_def : DefArrow writeLine := lift_def _
theorem Literal_def {Γ : Context} {r : Value Γ} (h0 : Term Γ r) :
    Def Γ (fun A w => Literal A (r A w)) := by
  unfold Literal
  route_form

theorem nxt_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Term Γ (fun A w => nxt A (s A w)) := by
  unfold nxt
  route_form

theorem block_def {Γ : Context} {s r n : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ n) :
    Term Γ (fun A w => block A (s A w) (r A w) (n A w)) := by
  unfold block
  route_form


@[simp] theorem append_std (x r : ℕ) :
    append genuine x r=encode (History.diagram x++[readLine r]) := eval_lift₂ _ _ _
@[simp] theorem writeLine_std (x : ℕ) : writeLine genuine x=encode (readLine x) :=
  eval_lift _ _
@[simp] theorem block_std (s r n : ℕ) :
    blockAt (block genuine s r n) =
      (⟨History.diagram (raw genuine s)++[readLine r],n⟩ : Block) := by
  simp only [blockAt,↓pair_std,Nat.unpair_pair,append_std,History.diagram_encode]

theorem block_X (A : World) (s r n : A.N) :
    X A (block A s r n)=append A (raw A s) r := A.raw.left_pair ..
theorem block_M (A : World) (s r n : A.N) : copies A (block A s r n)=n := A.raw.right_pair ..

theorem block_ctrl (A : World) : ∀ s r n, ctrl A (block A s r n)=writeLine A r := by
  apply Arith.transfer (P:=fun A => ∀ s r n, ctrl A (block A s r n)=writeLine A r)
  · route_form
  intro s r n;rw [ctrl_std,block_std,writeLine_std]
  exact congrArg encode (lastLine ..)

theorem blockP (h : Literal A r) (s n) : P A (block A s r n)=pivot A r := by
  rw [P,block_ctrl,h]
theorem blockBase (h : Literal A r) (s n) : base A (block A s r n)=minPt A r := by
  rw [base,block_ctrl,h]

theorem append_drop (A : World) : ∀ x r, drop A (append A x r)=normalize A x := by
  apply Arith.transfer (P:=fun A => ∀ x r, drop A (append A x r)=normalize A x)
  · route_form
  intro x r
  rw [drop_std,append_std,diagram_encode,List.dropLast_concat,norm_std]

theorem append_size (A : World) : ∀ x r, size A (append A x r)=size A x+1 := by
  apply Arith.transfer (P:=fun A => ∀ x r, size A (append A x r)=size A x+1)
  · route_form
  intro x r
  rw [size_std,append_std,diagram_encode,List.length_append,List.length_singleton,add_std,size_std];rfl

theorem append_read (A : World) : ∀ x r, row A (append A x r) (size A x+1)=writeLine A r := by
  apply Arith.transfer (P:=fun A => ∀ x r, row A (append A x r) (size A x+1)=writeLine A r)
  · route_form
  intro x r
  rw [row_std,rowCode,append_std,diagram_encode,add_std,size_std,writeLine_std]
  exact congrArg encode (lastIn _ _)

theorem append_early (A : World) : ∀ x r i, 0 < i → i≤size A x → row A (append A x r) i=row A x i := by
  apply Arith.transfer (P:=fun A => ∀ x r i, 0 < i → i≤size A x → row A (append A x r) i=row A x i)
  · route_form
  intro x r i lo hi
  rw [lt_std] at lo
  rw [le_std,size_std] at hi
  rw [row_std,rowCode,append_std,diagram_encode,row_std,rowCode]
  exact congrArg encode (lineInitial (List.prefix_append _ _) hi lo)

theorem initial_self (A : World) : ∀ x, normalize A x=x → initial A x x := by
  apply Arith.transfer (P:=fun A => ∀ x, normalize A x=x → initial A x x)
  · route_form
  intro x h
  rw [initial,take_std,size_std,List.take_length]
  rwa [norm_std] at h

#print axioms append_early
#print axioms block_ctrl

end
end GapStudy.ThreeSort.Local.Arith.Moves
