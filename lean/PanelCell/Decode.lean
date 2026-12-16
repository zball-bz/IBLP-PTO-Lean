import PanelCell.Matched

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP IBLP.WF030 Ordinary
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

def column (A : World) (k s t y z j v w b : A.N) :=
  j≤midLen A k s t y ∧ part A k s t y j=v ∧ part A k s t y (j+1)=w ∧ φ A k z+j=b
theorem column_def {Γ : Context} {k s t y z j v w b : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ y) (h4 : Term Γ z) (h5 : Term Γ j) (h6 : Term Γ v) (h7 : Term Γ w) (h8 : Term Γ b) :
    Def Γ (fun A ctx => column A (k A ctx) (s A ctx) (t A ctx) (y A ctx) (z A ctx) (j A ctx) (v A ctx) (w A ctx) (b A ctx)) := by
  unfold column
  route_form


theorem cell_origin (A : World) : ∀ s r k t v w b, Scan A s r k t → Cell A (full A k (nxt A s)) v w b →
      ∃ x y z j, Cell A r x y z ∧ column A k s t y z j v w b := by
  apply Arith.transfer (P:=fun A => ∀ s r k t v w b, Scan A s r k t → Cell A (full A k (nxt A s)) v w b →
      ∃ x y z j, Cell A r x y z ∧ column A k s t y z j v w b)
  · route_form
  intro s r k t v w b d h
  rw [cell_std,full_std,read_code,nxt_std] at h
  obtain ⟨x,y,z,c,j,l,q,p,u⟩ := (matched d).decode h
  rw [filled d c] at l q p
  have g := (d.work.arrows _ _ _ ((cell_std ..).mpr c)).qeq
  refine ⟨x,y,z,j,(cell_std ..).mpr c,?_⟩
  rw [column,le_std,mid_length,add_std,add_std,part_std,part_std,φ_std,g]
  exact ⟨l,q,p,u⟩


theorem cell_hit (A : World) : ∀ s r k t x y z j, Scan A s r k t → Cell A r x y z →
    j≤midLen A k s t y →
    Cell A (full A k (nxt A s)) (part A k s t y j) (part A k s t y (j+1)) (φ A k z+j) := by
  apply Arith.transfer (P:=fun A => ∀ s r k t x y z j, Scan A s r k t → Cell A r x y z →
    j≤midLen A k s t y →
    Cell A (full A k (nxt A s)) (part A k s t y j) (part A k s t y (j+1)) (φ A k z+j))
  · route_form
  intro s r k t x y z j d c h
  have g := (d.work.arrows _ _ _ c).qeq
  rw [cell_std] at c
  rw [le_std,mid_length] at h
  rw [cell_std,full_std,read_code,add_std,add_std,nxt_std,part_std,part_std,φ_std,g]
  have a := (matched d).col c (j:=j) (by rw [filled d c];exact h)
  rwa [filled d c] at a

theorem cell_kept (A : World) : ∀ s r k t x y z j, Scan A s r k t → Cell A r x y z →
    slot A s y=0 → j≤midLen A k s t y → tagged A (full A k (nxt A s)) (φ A k z+j) := by
  apply Arith.transfer (P:=fun A => ∀ s r k t x y z j, Scan A s r k t → Cell A r x y z →
    slot A s y=0 → j≤midLen A k s t y → tagged A (full A k (nxt A s)) (φ A k z+j))
  · route_form
  intro s r k t x y z j d c p h
  have g := d.retain _ _ _ c p
  rw [keeps_std,nxt_std] at g
  rw [cell_std] at c
  rw [le_std,mid_length] at h
  rw [tagged_std,full_std,read_code,add_std,nxt_std,φ_std]
  exact Block.WellFilled.keep g (by rw [filled d c];exact h)


theorem cell_pad (A : World) : ∀ s r k t, Scan A s r k t →
    pad A k (nxt A s)=mid A k s t (center A r) ∧
    father A (full A k (nxt A s))=φ A k (father A r)+midLen A k s t (pivot A r) := by
  apply Arith.transfer (P:=fun A => ∀ s r k t, Scan A s r k t →
    pad A k (nxt A s)=mid A k s t (center A r) ∧
    father A (full A k (nxt A s))=φ A k (father A r)+midLen A k s t (pivot A r))
  · route_form
  intro s r k t d
  rw [pad_std,mid_std,nxt_std,center_std,father_std,full_std,read_code,
    add_std,φ_std,father_std,mid_length,pivot_std]
  refine ⟨congrArg encode (central_pad d),?_⟩
  have h := (matched d).father
  rw [filled d (d.work.form.standard.stop)] at h
  exact h

#print axioms cell_origin
#print axioms cell_hit
#print axioms cell_pad

end
end GapStudy.ThreeSort.Local.Arith.Moves
