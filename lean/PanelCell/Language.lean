import PanelTack.Empty

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Actual short, middle and complex rows in the arithmetic model.
The single appended row is required to occur in a genuine history.
Its Shape and Checked witnesses then follow at the standard numbers. -/
open Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

abbrev atN (A : World) (r i : A.N) := nth A (pts A r) i
abbrev dst (A : World) (r i : A.N) := atN A r (period A r+i)
abbrev head (A : World) (r : A.N) := dst A r 0
abbrev tagged (A : World) (r i : A.N) := occurs A i (marks A r)
abbrev mentions (A : World) (r i : A.N) := occurs A i (pts A r)
abbrev pile (A : World) (s r : A.N) := append A (raw A s) r
abbrev Large (A : World) (r : A.N) := 1<period A r ∧ 1+1≤count A r
def Form (A : World) (s r : A.N) := Literal A r ∧ Reach A (pile A s r) ∧ Large A r
def Cell (A : World) (r x y b : A.N) :=
  ∃ i, i+1<count A r ∧ atN A r i=x ∧ atN A r (i+1)=y ∧ dst A r i=b

theorem atN_def : DefBinary atN := fun _ _ _ a b => nth_def (pts_def a) b
theorem dst_def : DefBinary dst := fun _ _ _ a b => atN_def a (add_def (period_def a) b)
theorem head_def : DefArrow head := fun _ _ a => dst_def a zero_def
theorem tagged_def : DefRelation tagged := fun _ _ _ a b => occurs_def b (marks_def a)
theorem mentions_def : DefRelation mentions := fun _ _ _ a b => occurs_def b (pts_def a)
theorem pile_def : DefBinary pile := fun _ _ _ a b => append_def (raw_def a) b
theorem Large_def {Γ : Context} {r : Value Γ} (h0 : Term Γ r) :
    Def Γ (fun A ctx => Large A (r A ctx)) := by
  unfold Large
  route_form

theorem Form_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => Form A (s A ctx) (r A ctx)) := by
  unfold Form
  route_form

theorem Cell_def {Γ : Context} {r x y b : Value Γ} (h0 : Term Γ r) (h1 : Term Γ x) (h2 : Term Γ y) (h3 : Term Γ b) :
    Def Γ (fun A ctx => Cell A (r A ctx) (x A ctx) (y A ctx) (b A ctx)) := by
  unfold Cell
  route_form


@[simp] theorem pivot_std (x : ℕ) :
    pivot genuine x=(readLine x).pivot := eval_lift _ _
@[simp] theorem center_std (x : ℕ) :
    center genuine x=(readLine x).center := eval_lift _ _
@[simp] theorem father_std (x : ℕ) :
    father genuine x=(readLine x).father := eval_lift _ _
@[simp] theorem count_std (x : ℕ) :
    count genuine x=(readLine x).count := eval_lift _ _
@[simp] theorem period_std (x : ℕ) :
    period genuine x=(readLine x).period := eval_lift _ _
@[simp] theorem minPt_std (x : ℕ) :
    minPt genuine x=(readLine x).minPt := eval_lift _ _
@[simp] theorem pts_std (r : ℕ) : pts genuine r=encode (readLine r).pts := eval_lift _ _
@[simp] theorem marks_std (r : ℕ) : marks genuine r=encode (readLine r).marks := eval_lift _ _
@[simp] theorem atN_std (r i : ℕ) : atN genuine r i=(readLine r).atN i := by
  rw [atN,nth_std,pts_std,read_nums];rfl
@[simp] theorem dst_std (r i : ℕ) : dst genuine r i=(readLine r).dst i := by
  rw [dst,atN_std,add_std,period_std];rfl
@[simp] theorem head_std (r : ℕ) : head genuine r=(readLine r).dst 0 := dst_std _ _
@[simp] theorem nxt_std (s : ℕ) : nxt genuine s=(History.diagram (raw genuine s)).length+1 := by
  rw [nxt,add_std,size_std];rfl

@[simp] theorem tagged_std (r i : ℕ) : tagged genuine r i ↔ i∈(readLine r).marks := by
  rw [tagged,occurs_std,marks_std,read_nums]
@[simp] theorem mentions_std (r i : ℕ) : mentions genuine r i ↔ i∈(readLine r).pts := by
  rw [mentions,occurs_std,pts_std,read_nums]
@[simp] theorem cell_std (r x y b : ℕ) :
    Cell genuine r x y b ↔ IBLP.WF030.Cell (readLine r) x y b := by
  unfold Cell IBLP.WF030.Cell
  exact exists_congr fun i => by rw [lt_std,add_std,atN_std,atN_std,dst_std,count_std];rfl

theorem Form.standard {s r : ℕ} (h : Form genuine s r) :
    IBLP.WF030.Complex (readLine r) ((History.diagram (raw genuine s)).length+1) := by
  obtain ⟨_,g,q,a⟩ := h
  rw [pile,append_std,reach_lit] at g
  rw [lt_std,period_std] at q
  rw [le_std,add_std,count_std] at a
  refine ⟨?_,q,a⟩
  have u := (IBLP.WF030.sound030.ofPath g.path).rows _
    (Nat.succ_pos (History.diagram (raw genuine s)).length) (by rw [List.length_append,List.length_singleton])
  rwa [IBLP.WF030.lastIn] at u

#print axioms cell_std
#print axioms Form.standard

end
end GapStudy.ThreeSort.Local.Arith.Moves
