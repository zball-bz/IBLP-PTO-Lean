import GapBridge.RowsHistory

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneBuild.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}


theorem build (n : Num V) (P : PairGraph.Defines H A.pair)
    (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (room : ∀ B : Finset U, ∃ (N : Num V) (G : PacketTower.Data H (k+1) N) (o : U),
      Mem V o G.d ∧ (∀ x ∈ B, Mem V x (G.L (G.start o))) ∧ Nonempty (Schedule G n o)) :
    ∃ (T : Fin 1 → U) (R : Edges H k), Represents H A T R ∧ Restricted H n A R := by
  obtain ⟨B,p⟩ := output_params P D h n
  obtain ⟨N,G,o,_,par,⟨L⟩⟩ := room B
  let clean := fun g => ∀ z, Mem V z g →
    ∃ t : Idx H k, Good n t ∧ ∃ x, Code A z t x
  have step (s : Idx H k) (gs : Good n s) (ih : ∀ t, Good n t → t < s → L.Done A t) :
      ∃ i j, L.StepAt s i j ∧
        ∃ g, Mem V g (G.L j) ∧ Check n A (read A g) s ∧ clean g := by
    have past (t : Idx H k) (gt : Good n t) (l : t < s) :
        ∃ g, Mem V g (G.L (L.tick s)) ∧ Check n A (read A g) t := by
      obtain ⟨i,j,s₀,g,a,v⟩ := ih _ gt l
      exact ⟨g,G.nested _ _ (L.earlierAt gt gs l s₀) (.inl (L.below gs)) _ a,v⟩
    obtain ⟨i,j,f⟩ := L.roomAt gs
    have m := L.mem gs
    let u := G.L (L.tick s)
    have height : Mem V H.height u := G.height _ m
    have tr : Head.Trans V u := G.trans _ (.inl (L.below gs))
    have w : Mem V H.omega u := tr _ (G.contains m) _ ((H.old _).mp H.shared)
    have next := G.step (.inl f.1) f.2.1
    have incl := G.nested _ _ f.2.1.1 (.inl f.1)
    have inB (z) (h : z ∈ B) : Mem V z (G.L i) :=
      incl _ (G.nested _ _ (G.inc _ _ (L.above gs) m) (.inl (L.below gs)) _ (par _ h))
    obtain ⟨d,v,_,r⟩ := G.truth (.inl f.1)
    obtain ⟨g,a,e⟩ := p s u (G.L i) (G.L j) d v (G.trans _ (.inl f.1))
      inB (incl _ height) (incl _ w) (next.level H w) r (G.defn (.inl f.2.2.1) f.2.2.2 r)
    have C := closed_row G m
    refine ⟨i,j,f,g,a,L.validate past (fun _ d l => output_iff h d l e C incl tr w height),?_⟩
    intro z a
    obtain ⟨_,t,d,_,x,b,_⟩ := (e _).mp a
    exact ⟨t,d,x,b⟩
  have done : ∀ t, Good n t → L.Done A t := by
    refine L.induction (P := L.Done A) (L.done_small P D) ?_
    intro t gt ih
    obtain ⟨i,j,q,g,a,b,_⟩ := step t gt ih
    exact ⟨i,j,q,g,a,b⟩
  obtain ⟨_,_,_,g,_,p,c⟩ := step (finish H k n) (good_finish _ _ _) (fun _ gt _ => done _ gt)
  exact extract h p c

#print axioms build
end OmegaY.PTO.Gap.Thin.ParameterRows
