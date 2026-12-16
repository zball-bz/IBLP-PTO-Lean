/-
Adapted from OneYTruth/Gap/RowRecBuild.lean and RowRecRows.lean in
Phyrion1343/WO-PTO-Lean, b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0. See ../LICENSE-WO-PTO-Lean.
Modification: construct the histories over a bare base with a
positive window of k+1 letters for k+1 ordinary digits, omitting
impossible requests. No fixed packet dimension occurs.
-/
import Tiers.Induction

namespace OmegaY.PTO.Gap.Thin.RowRec.Stacked
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

theorem build (supply : GapStudy.Window.Supply H (k+1))
    (P : PairGraph.Defines H A.pair)
    (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (s : Request H k r) (live : Live s) :
    ∃ g, Valid A (read A g) s ∧ ∀ z, Mem V z g →
      ∃ t : Request H k r, ∃ x, Code A z t x := by
  obtain ⟨B,p⟩ := write_params P D h (k+1) r
  obtain ⟨c,G,L,par⟩ := usable supply B r
  let clean := fun g => ∀ z, Mem V z g →
    ∃ t : Request H k r, ∃ x, Code A z t x
  have step (s : Request H k r) (v : Live s) (ih : ∀ t, Live t → t < s → L.Done A t) :
      ∃ i j, L.StepAt s i j ∧
        ∃ g, Mem V g (G.L j) ∧ Valid A (read A g) s ∧ clean g := by
    have past (t : Request H k r) (w : Live t) (l : t < s) :
        ∃ g, Mem V g (G.L (L.tick s)) ∧ Valid A (read A g) t := by
      obtain ⟨i,j,s₀,g,a,vv⟩ := ih _ w l
      exact ⟨g,G.F.nested H _ _ (L.earlierAt w v l s₀) (.inl (L.below _)) _ a,vv⟩
    obtain ⟨i,j,f⟩ := L.roomAt s v
    let u := G.L (L.tick s)
    have room := G.room (.inl (L.below s)) (L.above s v)
    have height : Mem V H.height u := room.2.2
    have tr : Head.Trans V u := room.1
    have w : Mem V H.omega u := room.2.1 _ ((H.old _).mp H.shared)
    have next := G.step (.inl f.1) f.2.1
    have incl := G.F.nested H _ _ f.2.1.1 (.inl f.1)
    have inB (z) (h : z ∈ B) : Mem V z (G.L i) := incl _ (par s v _ h)
    obtain ⟨d,v₁,y⟩ := G.F.rows _ (.inl f.1)
    have r := (G.F.run.2.2.2.1 _ _ _ _ y).2.2.1
    obtain ⟨g,a,e⟩ := p s u (G.L i) (G.L j) d v₁ (G.F.trans H _ (.inl f.1))
      inB (incl _ height) (incl _ w) (next.level H w) r
      ((G.equation (.inl f.2.2.1)).defn _ f.2.2.2 _ _ r)
    have C := GapStudy.Window.book_closed G (L.below s) (L.above s v) (L.lim s v)
    refine ⟨i,j,f,g,a,L.validate past (fun _ l => write_iff h l e C incl tr w height),?_⟩
    intro z a
    obtain ⟨_,t,_,x,b,_⟩ := (e _).mp a
    exact ⟨t,x,b⟩
  have done : ∀ t, Live t → L.Done A t := by
    refine L.induction (P := L.Done A) (L.done_small P D) ?_
    intro t v ih
    obtain ⟨i,j,q,g,a,b,_⟩ := step t v ih
    exact ⟨i,j,q,g,a,b⟩
  obtain ⟨_,_,_,g,_,p,c⟩ := step s live (fun t v _ => done t v)
  exact ⟨g,p,c⟩

theorem rows (supply : GapStudy.Window.Supply H (k+1))
    (P : PairGraph.Defines H A.pair)
    (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (r : ℕ) :
      letI := numOrder H
    ∃ (T : Fin (r+1) → U) (R : InternalHull.Rel (k+1) (r+1) (Axis H)),
      RowMatrix.Represents H A T R ∧
      InternalHull.Rows (DiagramCode.language H A (k+1) (r+1)) R (a H) := by
  obtain ⟨g,q,c⟩ := build supply P D h (last H (k+1) r) (.inr rfl)
  exact extract h (fun t => q.restrict (le_last t)) c

#print axioms rows
end OmegaY.PTO.Gap.Thin.RowRec.Stacked
