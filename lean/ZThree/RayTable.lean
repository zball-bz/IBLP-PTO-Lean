import ZThree.RayExtend

/-! Existence of the full internally finite ray table. The code
of a board, its positions and its outgoing maps are the only
inputs. No table of composites is postulated. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem ray_row (H : Gauge W K P G) (m : W.has d) (p : W.has g) (n : M.N) :
    ∃ h, W.has h ∧ ∀ z, mem z h ↔ ∃ i, Ray A (sheet d) 0 i n ∧
      z=pair (addr D i n) (rayValue t d g i n) := by
  have w := (Active.one m).extra p
  have q := w.extra (Scope.down H.numbers.omega (nat_mem D n))
  have h := term_image (H:=H)
    (L:=fun z i => Ray A (sheet z.1.1) 0 i (digit z.2))
    (f:=fun z i => pair (addr D i (digit z.2)) (rayValue t z.1.1 z.1.2 i (digit z.2)))
    q (by lab_form) (by lab_form)
  dsimp only at h
  rw [digit_num] at h
  exact h

theorem fill_rays (H : Gauge W K P G) (m : W.has d) (r : Arith.Moves.Route A (sheet d)) :
    ∀ n, ∃ g, W.has g ∧ Filled t d n g := by
  refine number_object (Q:=fun d n g => Filled t d n g) (Active.one m)
    (cert_Filled t (Datum.var (x:=id) (H:=H) (τ:=OneArg D) rfl).fst.fst
      (Datum.snd _ _).fst.digit (Datum.snd _ _)) ?_ ?_
  · refine ⟨top D,H.numbers.zero,fun z => iff_of_false (nat_zero z) ?_⟩
    rintro ⟨⟨i,j⟩,⟨l,_⟩,_⟩
    exact (zero_bound A j).not_gt l
  intro n g h e
  obtain ⟨p,w,s⟩ := ray_row t H m h n
  exact ⟨_,Scope.union (Scope.dbl h w),e.next r s⟩

theorem all_rays (H : Gauge W K P G) (m : W.has d) (r : Arith.Moves.Route A (sheet d)) :
    ∃ g, W.has g ∧
      Writes (fun ij : (A).N × (A).N => addr D ij.1 ij.2)
        (fun ij => Ray A (sheet d) 0 ij.1 ij.2)
        (fun ij => rayValue t d g ij.1 ij.2) g := by
  obtain ⟨g,h,e⟩ := fill_rays t H m r ((A).raw.S (tip A (sheet d)))
  refine ⟨g,h,fun z => (e _).trans ?_⟩
  refine exists_congr fun ij => and_congr (and_iff_right_of_imp ?_) Iff.rfl
  exact fun f => (lt_next A _ _).mpr (r.stem.max _ f.active.1)

theorem complete_board (H : Gauge W K P G) (h : W.has d)
    (v : Live A (sheet d)) (n : Normalize A (sheet d))
    (p : Positions t d) (q : Heads t d) (z : Body d) :
    ∃ w, W.has w ∧ Board t w ∧ sheet w=sheet d ∧ labels w=labels d ∧ arrows w=arrows d := by
  obtain ⟨g,m,e⟩ := all_rays t H h v.1
  let w := board D (sheet d) (labels d) (arrows d) g
  have f := z.fields
  have k : W.has w := Scope.pair (Scope.down H.numbers.omega (nat_mem _ _))
    (Scope.pair (Scope.lower h f.1) (Scope.pair (Scope.lower h f.2.1) m))
  have hit (i j) (b : Ray A (sheet d) 0 i j) :
      valOf g (addr D i j)=rayValue t d g i j :=
    e.value (addr_inj (D:=D) t) (i:=(i,j)) b
  refine ⟨w,k,⟨body_board _,by rw [show sheet w=sheet d from sheet_board _];exact v,
    by rw [show sheet w=sheet d from sheet_board _];exact n,?_,?_,?_,?_⟩,
    sheet_board _,labels_board _,arrows_board _⟩
  · simp only [Positions,w,sheet_board,labels_board]
    exact Writes.same p (fun _ _ => by rw [pos,pos,labels_board])
  · simp only [Heads,w,sheet_board,arrows_board]
    exact Writes.same q (fun _ _ => by rw [J,J,arrows_board])
  · simp only [Records,w,sheet_board,rayAt,rays_board]
    exact e.same fun ij a => (hit _ _ a).symm
  simp only [Computed,w,sheet_board,rayAt,rays_board,J,arrows_board]
  intro i j l
  erw [hit _ _ l]
  unfold rayValue J
  split <;> tauto

#print axioms complete_board
end GapStudy.ThreeSort.Local.Obj.Lab
