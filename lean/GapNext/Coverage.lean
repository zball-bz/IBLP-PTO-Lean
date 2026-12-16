import GapNext.Determinacy

/-! Every element of every internally indexed level has a name in
the root. This uses a bounded induction along the offset chart.
In particular a countable collection of early names is not assumed. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


/-- The root may be either the head or one of its old limit levels. -/
structure BaseOK (H : HeadData V) (B : U) : Prop where
  sub : PacketTower.Below V B H.carrier
  trans : Head.Trans V B
  omega : Mem V H.omega B
  closed : Closed V B

namespace BaseOK
variable (base : BaseOK H B)
include base
theorem literal (m : Mem V x B) : ∃ z, Mem V z B ∧ Literal H z x :=
  literal_in H base.closed base.trans base.omega base.sub m

theorem token (mi : Mem V i B) (mf : Mem V f B) (mr : Mem V r B) :
    ∃ z, Mem V z B ∧ Token H z i f r :=
  token_in H base.closed base.sub mi mf mr

theorem code (w : Parse.Well V f n) : Mem V f B :=
  syntax_in H base.closed base.trans base.omega w

theorem tuple (d : Val.Domain V B D) (m : Mem V v D) : Mem V v B :=
  Skolem.tuples_in H base.trans base.omega base.closed d m

theorem instructions (d : Levels.Legal V (Truth.tests V) a D f v) : Mem V f B := by
  obtain ⟨_,_,_,_,_,w⟩ := d
  exact base.code w

end BaseOK

namespace Tower
variable (S : Tower H P q)

def Covers (i : U) := ∀ x, Mem V x (S.L i) → ∃ z, Mem V z S.root ∧ S.At i z x

theorem root_domain : ∃ d, Val.Domain V S.root d := by
  obtain ⟨z,l,k⟩ := S.origin
  rw [←S.atZero l k]
  exact ⟨_,(S.test l).1⟩

theorem get_names (ok : BaseOK H S.root) (mi : Levels.Through V q i) (h : S.Covers i)
    (v0 : Mem V v (S.D i)) : ∃ r, Mem V r S.root ∧ Link H P (S.At i) r v := by
  obtain ⟨d,g⟩ := S.root_domain
  have f := ((S.test mi).1.1 v).mp v0
  obtain ⟨r,l,t⟩ := Link.choose_left H (S.at_bounded i) S.base_in g
    (fn_mono f (S.level mi)) (by
      intro j y e
      obtain ⟨_,_,_,rng⟩ := f
      exact h y (rng _ _ e))
  exact ⟨r,ok.tuple g l,t⟩

theorem name_definition (ok : BaseOK H S.root) (q0 : Mem V q S.root)
    (mi : Levels.Through V q i) (jl : Mem V j i) (h : S.Covers j)
    (d : Description V (S.L j) (S.D j) (S.T j) f v x) :
    ∃ z, Mem V z S.root ∧ S.At i z x := by
  have m := mi.down S.ord jl
  obtain ⟨r,y,t⟩ := S.get_names ok (.inl m) h d.1.1
  obtain ⟨z,p,a⟩ := ok.token (ok.trans _ q0 _ m) (ok.instructions d.1) y
  exact ⟨z,p,S.apply_node m a (ok.sub _ p) d t,(a.early (ok.sub _ p)).mpr jl⟩

theorem covers_small : Def V {id} (fun i => Levels.Through V q i ∧ S.Covers i) := by
  refine S.read (Q:=fun i L _ _ => ∀ x, Mem V x L → ∃ z, Mem V z S.root ∧ S.At i z x)
    PacketTower.ident ?_
  intro Y Δ π h l d t m _ _
  refine all_in m ?_
  intro Z Θ ρ a x r
  exact exists_mem (.const S.root)
    (S.at_small (((h.trans a).term PacketTower.ident).fst id) (Term.snd _ id) (r.fst id))

theorem coverage (ok : BaseOK H S.root) (q0 : Mem V q S.root)
    (m : Levels.Through V q i) : S.Covers i := by
  suffices t : ∀ j, Levels.Through V q j → Levels.Through V q j ∧ S.Covers j from
    (t _ m).2
  apply PacketTower.induction H S.ord S.covers_small
  intro j e ih
  refine ⟨e,?_⟩
  intro x mx
  rcases S.birth_of_limit e mx with p|⟨k,l,f,v,d⟩
  · obtain ⟨z,u,w⟩ := ok.literal p
    exact ⟨z,u,S.direct w (ok.sub _ u) p j⟩
  exact S.name_definition ok q0 e l (ih k l).2 d

theorem named (ok : BaseOK H S.root) (q0 : Mem V q S.root)
    (m : Mem V x (S.L q)) : ∃ z, Mem V z S.root ∧ S.Value z x := by
  obtain ⟨z,h,t⟩ := S.coverage ok q0 (.inr rfl) x m
  exact ⟨z,h,t.1⟩

end Tower
#print axioms Tower.name_definition
#print axioms Tower.covers_small
#print axioms Tower.coverage
#print axioms Tower.named
end GapStudy.GapNext

