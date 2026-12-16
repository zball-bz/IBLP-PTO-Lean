import GapNext.BroadObstruction

/-! The transitive open restriction of an arbitrary finite global boundary is represented by the given terminal carrier. No satisfaction relation at that carrier is used. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

structure SetCut (V : ℕ → U → U → Prop) (blocks : ℕ := 0) extends Chain V blocks where
  carrier : U
  covered : ∀ x, toChain.inside x ↔ Mem V x carrier

variable {blocks : ℕ} {N : U} (S : Chain V blocks)
    (step : Check.Succ V S.R N)
    (times : Index.Times V S.M.height N c) (run : Strict V c g z)

theorem covers_iff : Check.Succ V S.R N → Index.Times V S.M.height N c → Strict V c g z →
    ∀ x, S.inside x ↔ Mem V x z := by
  intro s m e
  obtain ⟨A⟩ := chart m
  have v : Mem V S.R N := (s S.R).mpr (.inr rfl)
  have chosen {q t} (h : Pos S.head S.R q t) :
      Index.Row V A.graph S.R q t := by
    obtain ⟨u,k⟩ := A.total S.R q ⟨v,h.right⟩
    exact univocal S.head (restrict_chart S.head A m.2.1 k) h.cert ▸ k
  have below {q t} (h : Pos S.head S.R q t) : Mem V t c := (A.clean.typed (chosen h)).2
  intro x
  constructor
  · rintro ⟨d,⟨q,t,f,B,rfl⟩,p⟩
    obtain ⟨v,t',r⟩ := B.F.run.2.2.2.2
    exact e.subset ((e.coherent S.head (below f) B.F.run (.inr rfl) _ _ _).mpr r) _ p
  intro p
  obtain ⟨i,a,v',t,r,h⟩ := (e.2.2.2.2 _).mp p
  obtain ⟨j,k,row⟩ := A.onto i (e.pre r)
  obtain ⟨jN,ka⟩ := (A.clean.typed row).1
  obtain ⟨q,kq,qa⟩ := height_open S.head _ ka
  obtain ⟨b,d,f,B,rfl⟩ := S.stage qa
  have ij : Mem V i b := (A.cmp _ _ _ row _ _ _ (chosen f)).2.mpr
    (((s _).mp jN).imp_right fun h => ⟨h,kq⟩)
  have w := B.F.unique ((e.coherent S.head (below f) B.F.run (.inl ij) _ _ _).mp r)
  refine ⟨_,⟨q,b,f,B,rfl⟩,?_⟩
  rw [B.end_eq]
  exact B.F.nested S.head _ _ ij (.inr rfl) _ (w ▸ h)

theorem set_cut_at (M : Ground V) (s : Global M.toHeadData (blocks+2)) :
    ∃ C : SetCut V blocks, C.M=M := by
  have a := s
  obtain ⟨N,c,g,z,hn,h,m,_⟩ := s
  obtain ⟨R,r,u⟩ := hn
  have l := one_instance M (n:=blocks) r
  let T : Chain V blocks := ⟨M,R,r,l.2.1.mp (l.2.2.mp a).1⟩
  exact ⟨⟨T,z,covers_iff T u h m⟩,rfl⟩

theorem set_cut (M : Ground V) (s : Global M.toHeadData 2) :
    ∃ C : SetCut V, C.M=M := set_cut_at M s

namespace SetCut
variable (C : SetCut V blocks)

theorem trans : Head.Trans V C.carrier := by
  intro x h y v
  exact (C.covered y).mp (C.down ⟨x,(C.covered x).mpr h⟩ y v)

theorem in_cut (x : C.Obj) : Mem V x.val C.carrier := (C.covered x.val).mp x.property
theorem cut_model (C : SetCut V) : ∀ p ∈ RealGap.cut, Valid C.rel (fun _ => True) p := by
  letI : Nonempty C.Obj := ⟨C.om⟩
  apply RealGap.same_models.mpr
  rintro _ (rfl|h)
  · exact (Syntax.cover_valid C.core C.index).mpr C.exhaust
  exact C.counter.1 _ h

#print axioms set_cut
#print axioms cut_model
end SetCut
end GapStudy.GapNext.Ceiling
