import GapNext.Hull

/-! The graph at offset i is read by a common name in the closed
old root. The induction invariant includes agreement of *availability*
of every retained name, not only agreement on names already valued
on both sides. -/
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


namespace Hull
variable {S L : Tower H P q}
variable {i' x' y' : X → U}

def Rel (S L : Tower H P q) (i x y : U) :=
  ∃ z, Mem V z L.root ∧ S.At i z x ∧ L.At i z y

def Agreement (S L : Tower H P q) (i : U) :=
  ∀ z, Mem V z L.root → ((∃ x, Mem V x P ∧ S.At i z x) ↔ (∃ y, Mem V y P ∧ L.At i z y))

structure Iso (S L : Tower H P q) (i : U) : Prop where
  names : Agreement S L i
  pair : ∀ {x y u v}, Rel S L i x y → Rel S L i u v →
    (x=u ↔ y=v) ∧ (Mem V x u ↔ Mem V y v)

theorem rel_small (S L : Tower H P q) (e : Term Γ i') (m : Term Γ x') (n : Term Γ y') :
    Def V Γ (fun z => Rel S L (i' z) (x' z) (y' z)) :=
  exists_mem (.const L.root) ((S.at_small (e.fst id) (.snd _ id) (m.fst id)).and
    (L.at_small (e.fst id) (.snd _ id) (n.fst id)))

theorem rel_bounded (S L : Tower H P q) (i : U) : HeadClock.Small₂ V (Rel S L i) :=
  fun x y => rel_small S L (.const i) x y

theorem agreement_small (S L : Tower H P q) (e : Term Γ i') :
    Def V Γ (fun z => Agreement S L (i' z)) := by
  refine all_in (.const L.root) ?_
  intro Y Δ π m z h
  exact (exists_mem (.const P) (S.at_small ((m.term e).fst id) (h.fst id) (.snd _ id))).iff
    (exists_mem (.const P) (L.at_small ((m.term e).fst id) (h.fst id) (.snd _ id)))

theorem Rel.bound (r : Rel S L i x y) : Mem V x P ∧ Mem V y P := by
  obtain ⟨_,_,h,k⟩ := r
  exact ⟨h.1.2.1,k.1.2.1⟩

theorem Rel.left (r : Rel S L i x y) (m : Levels.Through V q i) : Mem V x (S.L i) := by
  obtain ⟨_,_,h,_⟩ := r
  exact h.layer m

theorem Rel.right (r : Rel S L i x y) (m : Levels.Through V q i) : Mem V y (L.L i) := by
  obtain ⟨_,_,_,h⟩ := r
  exact h.layer m

theorem Rel.kept (r : Rel S L i x y) : Kept S L x := by
  obtain ⟨z,p,h,_⟩ := r
  exact ⟨z,p,h.1⟩

theorem Rel.weaken (r : Rel S L i x y) (b : Mem V i j) (m : Levels.Through V q j) :
    Rel S L j x y := by
  obtain ⟨z,p,h,l⟩ := r
  exact ⟨z,p,h.weaken b (m.ord S.ord),l.weaken b (m.ord S.ord)⟩

theorem iso_small (S L : Tower H P q) : Def V {id} (Iso S L) := by
  have d : Def V {id} (fun i => Agreement S L i ∧ ∀ x, Mem V x P → ∀ y, Mem V y P →
      Rel S L i x y → ∀ u, Mem V u P → ∀ v, Mem V v P → Rel S L i u v →
        (x=u ↔ y=v) ∧ (Mem V x u ↔ Mem V y v)) := by
    refine (agreement_small S L ident).and (all_in (.const P) ?_)
    intro X Γ π a x t
    refine all_in (.const P) ?_
    intro Y Δ ρ b y l
    let f := b.term t
    let c := (a.trans b).term PacketTower.ident
    refine (rel_small S L c f l).imp (all_in (.const P) ?_)
    intro Z Θ τ d u h
    refine all_in (.const P) ?_
    intro W Ξ σ e v p
    let k := d.trans e
    exact (rel_small S L (k.term c) (e.term h) p).imp
      (((Def.eq (k.term f) (e.term h)).iff (Def.eq (k.term l) p)).and
        ((Def.mem (k.term f) (e.term h)).iff (Def.mem (k.term l) p)))
  apply d.congr
  intro i
  exact ⟨fun h => ⟨h.1,fun r s => h.2 _ r.bound.1 _ r.bound.2 r _ s.bound.1 _ s.bound.2 s⟩,
    fun h => ⟨h.names,fun _ _ _ _ r _ _ _ _ s => h.pair r s⟩⟩

theorem Agreement.to_right (w : Agreement S L i) (mz : Mem V z L.root) (r : S.At i z x) :
    ∃ y, L.At i z y := by
  obtain ⟨y,_,d⟩ := (w z mz).mp ⟨x,r.1.2.1,r⟩
  exact ⟨y,d⟩

theorem Agreement.to_left (w : Agreement S L i) (mz : Mem V z L.root) (r : L.At i z y) :
    ∃ x, S.At i z x := by
  obtain ⟨x,_,d⟩ := (w z mz).mpr ⟨y,r.1.2.1,r⟩
  exact ⟨x,d⟩

variable (h : Hull S L)
include h

theorem from_left (e : Levels.Through V q i) (w : Agreement S L i)
    (m : Mem V x (S.L i)) (k : Kept S L x) : ∃ y, Rel S L i x y := by
  obtain ⟨z,t,a⟩ := h.name e m k
  obtain ⟨y,b⟩ := w.to_right t a
  exact ⟨y,z,t,a,b⟩

theorem from_right (e : Levels.Through V q i) (w : Agreement S L i)
    (m : Mem V y (L.L i)) : ∃ x, Rel S L i x y := by
  obtain ⟨z,t,b⟩ := L.coverage h.small h.contains e y m
  obtain ⟨x,a⟩ := w.to_left t b
  exact ⟨x,z,t,a,b⟩

theorem fixed (xB : Mem V x L.root) (i : U) : Rel S L i x x := by
  obtain ⟨z,t,p⟩ := h.small.literal xB
  have old : Mem V x S.root := h.head.symm ▸ h.small.sub _ xB
  exact ⟨z,t,S.direct p (h.small.sub _ t) old i,L.direct p (h.small.sub _ t) xB i⟩

theorem fixed_member (ok : Iso S L i) (r : Rel S L i x y) (m : Mem V u L.root) :
    Mem V u x ↔ Mem V u y := (ok.pair (h.fixed m i) r).2

end Hull
#print axioms Hull.iso_small
#print axioms Hull.from_right
#print axioms Hull.from_left
end GapStudy.GapNext

