import GapNext.Names

/-! Bounded local certificates for evaluating old names. An application
consults precisely one row of the specified tower and an internally
finite tuple. The witness graph need not be a globally collected table. -/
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


variable {z' i' j' f' r' x' y' e' v' : X → U}

def Kid (H : HeadData V) (P j e z y : U) :=
  Mem V z H.carrier ∧ Mem V y P ∧ Early H z j ∧ Graph.Entry V e z y

theorem kid_small (H : HeadData V) (P : U) (j : Term Γ j') (e : Term Γ e') :
    SmallRel V Γ (fun u => Kid H P (j' u) (e' u)) := by
  intro Y Δ π m z y a b
  exact (Def.mem a (.const H.carrier)).and ((Def.mem b (.const P)).and
    ((early_small H a (m.term j)).and (Def.entry (m.term e) a b)))

def EdgeSub (V : ℕ → U → U → Prop) (a b : U) :=
  ∀ x y, Graph.Entry V a x y → Graph.Entry V b x y

theorem Kid.mono (sub : EdgeSub V a b) (h : Kid H P j a z y) : Kid H P j b z y :=
  ⟨h.1,h.2.1,h.2.2.1,sub _ _ h.2.2.2⟩

namespace Tower
variable (S : Tower H P q)

def Reads (i f v x : U) :=
  Levels.Through V q i ∧ Mem V x P ∧ Description V (S.L i) (S.D i) (S.T i) f v x

def Action (e z x : U) :=
  (Literal H z x ∧ Mem V x S.root) ∨ ∃ i, Mem V i q ∧
    ∃ f, Mem V f H.carrier ∧ ∃ r, Mem V r H.carrier ∧
      Token H z i f r ∧ ∃ v, Mem V v P ∧ S.Reads i f v x ∧ Link H P (Kid H P i e) r v

def Good (e : U) :=
  ∀ z, Mem V z H.carrier → ∀ x, Mem V x P → Graph.Entry V e z x → S.Action e z x

def Value (z x : U) :=
  Mem V z H.carrier ∧ Mem V x P ∧ ∃ e, Mem V e P ∧ S.Good e ∧ Graph.Entry V e z x

def At (i z x : U) := S.Value z x ∧ Early H z i

theorem reads_small (i : Term Γ i') (f : Term Γ f') (v : Term Γ v') (x : Term Γ x') :
    Def V Γ (fun y => S.Reads (i' y) (f' y) (v' y) (x' y)) := by
  have h := S.read (Q:=fun y l d t =>
      Mem V (x' y) P ∧ Evaluates H P l d t (f' y) (v' y) (x' y)) i
    (fun _ k _ _ _ a b c => (Def.mem (k.term x) (.const P)).and
      (evaluates_small H P a b c (k.term f) (k.term v) (k.term x)))
  apply h.congr
  intro y
  exact and_congr_right fun u => and_congr_right fun p =>
    evaluates_iff H S.store (S.inside u).1 p (S.test u)

theorem action_small (e : Term Γ e') (z : Term Γ z') (x : Term Γ x') :
    Def V Γ (fun y => S.Action (e' y) (z' y) (x' y)) := by
  refine ((literal_small H z x).and (Def.mem x (.const S.root))).or (some_in (.const q) ?_)
  intro Y Δ π a i l
  refine some_in (.const H.carrier) ?_
  intro Z Θ ρ b f m
  refine some_in (.const H.carrier) ?_
  intro W Λ τ c r n
  let k := a.trans (b.trans c)
  have ti := (b.trans c).term l
  have tf := c.term m
  refine (token_small H (k.term z) ti tf n).and (some_in (.const P) ?_)
  intro T Ξ σ d v t
  exact (S.reads_small (d.term ti) (d.term tf) t ((k.trans d).term x)).and
    (link_small H P (kid_small H P (d.term ti) ((k.trans d).term e)) (d.term n) t)

theorem good_small (e : Term Γ e') : Def V Γ (fun y => S.Good (e' y)) := by
  refine all_in (.const H.carrier) ?_
  intro Y Δ π m z v
  refine all_in (.const P) ?_
  intro Z Θ ρ n x w
  let f := (m.trans n).term e
  exact (Def.entry f (n.term v) w).imp (S.action_small f (n.term v) w)

theorem value_small (z : Term Γ z') (x : Term Γ x') :
    Def V Γ (fun y => S.Value (z' y) (x' y)) := by
  refine (Def.mem z (.const H.carrier)).and ((Def.mem x (.const P)).and (some_in (.const P) ?_))
  intro Y Δ π m e t
  exact (S.good_small t).and (Def.entry t (m.term z) (m.term x))

theorem at_small (i : Term Γ i') (z : Term Γ z') (x : Term Γ x') :
    Def V Γ (fun y => S.At (i' y) (z' y) (x' y)) :=
  (S.value_small z x).and (early_small H z i)

theorem value_bounded : HeadClock.Small₂ V S.Value := fun a b => S.value_small a b
theorem at_bounded (i : U) : HeadClock.Small₂ V (S.At i) := fun a b => S.at_small (.const i) a b

variable {S : Tower H P q}

theorem Action.mono (v : S.Action a z x) (l : EdgeSub V a b) : S.Action b z x := by
  rcases v with h|⟨i,m,f,d,r,u,t,v,w,k,h⟩
  · exact .inl h
  exact .inr ⟨i,m,f,d,r,u,t,v,w,k,h.mono (fun _ _ => Kid.mono l)⟩

theorem Value.open_graph (e : S.Value z x) :
    ∃ g, Mem V g P ∧ S.Good g ∧ S.Action g z x := by
  obtain ⟨a,b,g,m,h,r⟩ := e
  exact ⟨g,m,h,h z a x b r⟩

theorem Value.literal (e : S.Value z x) (p : Literal H z y) : x=y ∧ Mem V x S.root := by
  obtain ⟨_,_,_,⟨m,h⟩|⟨_,_,_,_,_,_,w,_⟩⟩ := e.open_graph
  · exact ⟨m.unique p,h⟩
  exact (p.not_token w).elim

theorem Value.application (e : S.Value z x) (p : Token H z i f r) :
    Mem V i q ∧ ∃ v, S.Reads i f v x ∧ Link H P (S.At i) r v := by
  obtain ⟨g,u,h,⟨m,_⟩|⟨j,k,w,_,s,_,t,v,_,a,b⟩⟩ := e.open_graph
  · exact (m.not_token p).elim
  obtain ⟨rfl,rfl,rfl⟩ := t.unique p
  exact ⟨k,v,a,b.mono (fun _ _ d =>
    ⟨⟨d.1,d.2.1,g,u,h,d.2.2.2⟩,d.2.2.1⟩)⟩

theorem At.layer (h : S.At i z x) (m : Levels.Through V q i) : Mem V x (S.L i) := by
  rcases h.2 with ⟨_,_,p⟩|⟨j,l,f,_,r,_,p⟩
  · exact S.base_below m _ (h.1.literal p).2
  obtain ⟨_,v,a,_⟩ := h.1.application p
  obtain ⟨s,t,e⟩ := PacketTower.succ H (m.ord S.ord) l
  have mx := S.at_next e (Levels.Through.trans S.ord m t) a.2.2
  rcases t with mi|rfl
  · exact S.nested mi m x mx
  exact mx

theorem Value.top (h : S.Value z x) : S.At q z x := by
  obtain ⟨_,_,_,⟨p,_⟩|⟨j,m,f,w,r,t,d,_⟩⟩ := h.open_graph
  · exact ⟨h,.inl ⟨x,p.down H.trans h.1,p⟩⟩
  exact ⟨h,.inr ⟨j,m,f,w,r,t,d⟩⟩

theorem Value.in_top (h : S.Value z x) : Mem V x (S.L q) :=
  h.top.layer (.inr rfl)

theorem At.weaken (h : S.At i z x) (m : Mem V i j) (t : Head.Ord V j) : S.At j z x := by
  refine ⟨h.1,?_⟩
  rcases h.2 with p|⟨k,z,w⟩
  · exact .inl p
  exact .inr ⟨k,t.1 _ m _ z,w⟩

end Tower
#print axioms Tower.at_bounded
#print axioms Tower.Value.application
#print axioms Tower.At.layer
end GapStudy.GapNext

