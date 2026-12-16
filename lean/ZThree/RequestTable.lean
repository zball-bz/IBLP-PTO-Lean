import ZThree.RequestCode

/-! The request has a real set graph. On each key there is
at most one possible prescribed preimage, by strictness of the
guide. The domain is bounded by the finite key panel. -/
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
variable {z₀ α β : Obj D} {ψ : Query}

theorem UsedKey.below (p : UsedKey t d i) (e : Admits α) : before i α := by
  obtain ⟨S,rfl⟩ := all_ordinals e.1.1
  exact (before_ordinal _ _).mpr (p.1.small.up (ordinal_lt.mp e.2).1)

theorem request_cut [_root_.Countable M.R] [_root_.Countable M.F]
    (H : Gauge W K P G) (t : History.TrueArithmetic M) (m : W.has d)
    (w : W.has g) (s : W.has α) (e : Admits α) (q : Segment α g) :
    ∃ h, W.has h ∧ exactGraph (Asking t d g) h := by
  let R := fun y => Asking t d g (fstOf y) (sndOf y)
  have b := (Datum.var (H:=H) (τ:=OneArg D) (x:=id) rfl).fst.fst
  have k := (Datum.snd H (OneArg D)).fst
  have l := Datum.snd H (extra (OneArg D))
  have p := (cert_Asking t b k l.first l.second).price
  have z : Subst W (OneArg D) (extra (extra (OneArg D))) (fun y => ((d,g),y)) :=
    ((Subst.one (Mark.const m)).bind (Mark.const w)).bind (Mark.id _)
  have y : Grade W false 1 (OneArg D) R := (p false).comp z
  have a := lower_owned s
  obtain ⟨h,u,f⟩ := H.rules.sep y (Scope.product a a)
  refine ⟨h,u,?_,?_⟩
  · intro t v
    obtain ⟨_,_,_,_,rfl⟩ := (mem_product _ _ _).mp ((f _).mp v).1
    exact ⟨_,_,rfl⟩
  intro i x
  refine (f _).trans ?_
  have h : R (pair i x) ↔ Asking t d g i x := by unfold R;rw [fst_pair,snd_pair]
  rw [h,pair_mem_product,lower_iff,lower_iff]
  exact and_iff_right_of_imp fun k => ⟨k.1.below e,q.dom k.2⟩

structure Queries {W : Scope D} (t : History.TrueArithmetic M) (d g h : Obj D) : Prop where
  graph : exactGraph (Asking t d g) h
  value : CompleteOn (domain h) h
  present : W.has h

theorem request_graph [_root_.Countable M.R] [_root_.Countable M.F]
    (H : Gauge W K P G) (t : History.TrueArithmetic M) (m : W.has d)
    (w : W.has g) (s : W.has α) (e : Admits α) (q : Segment α g) :
    ∃ h, Queries (W:=W) t d g h := by
  obtain ⟨h,v,p⟩ := request_cut H t m w s e q
  refine ⟨h,p,⟨⟨?_,?_⟩,?_⟩,v⟩
  · intro z l
    obtain ⟨x,y,rfl⟩ := p.1 z l
    exact ⟨x,At.in_domain l,_,rfl⟩
  · exact fun _ _ _ a b => map_inj q ((p.2 _ _).mp a).2 ((p.2 _ _).mp b).2
  intro x k
  obtain ⟨y,b⟩ := (mem_domain _ _).mp k
  exact At.row b

#print axioms request_graph
end GapStudy.ThreeSort.Local.Obj.Lab
