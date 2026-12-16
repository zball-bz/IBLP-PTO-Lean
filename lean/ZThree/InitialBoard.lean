import ZThree.BluePass
import ZThree.Compiled
import PanelTack.Empty

/-! The empty history has one marked root at the actual critical
position. The assertion used for the first defence is simply equality
with the constructed board, since there is no possible challenge. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

open Terms
variable {ψ : Query} {q : ℕ}
variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem from_blank (E : Arena W K q) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (b : Workspace v c) :
    ∃ d, Cert v E.G θ c (tag D 1) d ∧ sheet d=blank A 1 ∧ pos d (0 : (A).N)=c := by
  obtain ⟨m,x,y,z,g⟩ := blank_read A 1
  let f : Obj D → M.N → Obj D := fun u _ => u
  obtain ⟨d,wd,j⟩ := Lab.build t (H:=H) (p:=f) (q:=f) (Active.one b.present)
    (blank_live A 1) m (by unfold f;lab_form) (by unfold f;lab_form)
  have w : ∀ i, Arith.Moves.on A (sheet d) i → i=0 := by
    erw [j.sheet];exact fun i => (z i).mp
  have a : ∀ i, Arith.Moves.on A (sheet d) i → ¬hot A (sheet d) i := by
    erw [j.sheet]
    intro i k;rw [(z _).mp k];exact fun h => g.hot.mp h rfl
  have n : ∀ i k, ¬edge A (sheet d) i k :=
    fun _ _ e => e.lt.ne ((w _ e.left).trans (w _ e.right).symm)
  have r : pos d (0 : (A).N)=c := j.positions _ g.marked
  have e : Paint t v d := by
    refine ⟨j.board,?_,fun _ _ t => (n _ _ t).elim,fun _ m h => (a _ m h).elim,
      fun _ m h => (a _ m h).elim,fun _ _ t => (n _ _ t).elim⟩
    intro i l
    erw [w _ l,r];exact b.selected
  have u : RoomFor t c (tag D 1) d := by
    refine ⟨?_,fun _ m h => (a _ m h).elim⟩
    intro i l
    erw [w _ l,r,j.sheet,g.slot]
    exact .inr ⟨rfl,(tag_prev _ _).mpr ⟨0,Nat.zero_lt_one,rfl⟩⟩
  refine ⟨d,?_,j.sheet,r⟩
  refine defend p b (tag_mem D 1) wd e u (Q:=fun x => x=d) rfl
    (v.plain (Plain.eq (Mark.id W) (Mark.const wd))) ?_ ?_
  · rintro _ _ _ _ rfl
    unfold Good
    erw [j.sheet,x];exact E.empty
  rintro _ _ _ _ rfl k u e0
  have h := e0.boundary.gate
  erw [j.sheet] at h
  exact (no_cut _ _ _ h).elim

#print axioms from_blank

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Quiet.tip_eq (h : Quiet t c r d s) : pos s (tip A (sheet s))=c := by
  erw [h.1.joined.numeric.endAt];exact h.1.label

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Quiet.tip_slot (h : Quiet t c r d s) :
    natObj D (Arith.Moves.slot A (sheet s) (tip A (sheet s)))=r := by
  erw [h.1.joined.numeric.endAt];exact h.1.index

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem next_tag (D : Basis M) [OrderedBasis D] (n : ℕ) : mem (tag D n) (tag D (n+1)) :=
  (tag_prev _ _).mpr ⟨n,Nat.lt_succ_self _,rfl⟩

theorem from_pair (E : Arena W K q) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (b : Workspace v c) :
    ∃ d, Cert v E.G θ c (tag D 2) d ∧ sheet d=initialOne A ∧
      pos d (0 : (A).N)=c ∧ pos d (tip A (sheet d))=c := by
  obtain ⟨d,x,z,f⟩ := from_blank E p b
  have y : PairRow A (sheet d) := by erw [z];exact empty_pair A 1
  have j : pos d (tip A (sheet d))=c := by erw [z,(blank_read A 1).2.2.1,f]
  obtain ⟨s,m,h,e⟩ := pair_cert E p b.present x y j b (tag_mem D 2) (.inr ⟨rfl,next_tag D 1⟩)
  exact ⟨s,m,by erw [e,z],(h.1.joined.positions _ y.live.1.stem.root).trans f,h.tip_eq⟩

theorem from_triple (E : Arena W K q) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (z : Answers t v E.G θ ψ) (u : v.Enough E.G θ [ψ]) :
    ∃ d, Cert v E.G θ (ordinal K) (tag D 3) d ∧ sheet d=initialTwo A ∧
      pos d (0 : (A).N)=ordinal K ∧ pos d (tip A (sheet d))=ordinal K ∧
      natObj D (Arith.Moves.slot A (sheet d) (tip A (sheet d)))=tag D 2 := by
  have w : Workspace v (ordinal K) := ⟨H.force.data.first.1,v.pos_fixed (.inl rfl)⟩
  obtain ⟨d,a,e,b,h⟩ := from_pair E p w
  have r : Arith.Moves.Triple A (sheet d) 0 := by erw [e];exact first_three A 1
  have L := works_long E p z w.present (.inl ⟨rfl,u⟩)
  obtain ⟨s,m,j,f⟩ := three_cert p w.present a r h L w (tag_mem D 3) (.inr ⟨rfl,next_tag D 2⟩)
  exact ⟨s,m,by erw [f,e],(j.1.joined.positions _ r.live.1.stem.root).trans b,j.tip_eq,j.tip_slot⟩

#print axioms from_triple

theorem from_platform (E : Arena W K q) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (z : Answers t v E.G θ ψ) (u : v.Enough E.G θ [ψ])
    (m : W.has c) (l : High W K c) :
    ∃ d, Cert v E.G θ c (tag D 1) d ∧ sheet d=platform A ∧
      pos d (0 : (A).N)=ordinal K ∧ pos d (tip A (sheet d))=c := by
  obtain ⟨d,a,e,b,h,f⟩ := from_triple E p z u
  have w : Workspace v c := ⟨m,v.pos_fixed (.inr l)⟩
  have x := H.force.data.first.1
  have q := (a.paint p x).base.live.1.stem
  have y : Arith.Moves.slot A (sheet d) (tip A (sheet d))≠0 := by
    intro r
    erw [r] at f
    exact (show (0:ℕ)≠2 by decide) (tag_injective D f)
  have pos0 : 0 < tip A (sheet d) := lt_of_le_of_ne (zero_bound _ _) (fun g =>
    y (by erw [←g];exact q.first))
  obtain ⟨s,k,r⟩ := a.promote p x w 0 (.inl ⟨y,by erw [h];exact earlier l.2.1⟩)
  exact ⟨s,k,by erw [r.code,e];rfl,(r.fold.recognized.below q.root (pos0.trans_eq r.final.symm)).trans b,r.pos⟩

#print axioms from_platform
end GapStudy.ThreeSort.Local.Obj.Lab
