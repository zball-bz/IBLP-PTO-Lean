import GapNext.Tarski

/-! Lifting definitions on a fixed code. Parameters use the same
internally finite list of old names on both sides. -/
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
variable {p : U}

theorem lift_name (U₁ U₂ : Tower H P q) {B : U} (ok : BaseOK H B)
    (incl : PacketTower.Below V B U₂.root) (_e : Levels.Through V q i)
    (prior : ∀ j, Mem V j i → ∀ r, Mem V r B → ∀ a, U₁.At j r a → ∃ b, U₂.At j r b)
    (mz : Mem V z B) (use : U₁.At i z x) :
    ∃ y, U₂.At i z y := by
  have c := ok.sub _ mz
  rcases use.2 with ⟨x,_,l⟩|⟨j,m,f,_,r,_,n⟩
  · exact ⟨x,U₂.direct l c (incl _ (l.down ok.trans mz)) i⟩
  obtain ⟨jj,v,d,t⟩ := use.1.application n
  have atj := d.1
  have kr := (n.down ok.trans mz).2.2
  have get (l p) (a : Graph.Entry V r l p) : ∃ t, Mem V t (U₂.L j) ∧ U₂.At j p t := by
    obtain ⟨_,_,b⟩ := t.left a
    obtain ⟨y,g⟩ := prior j m p (entry_in ok.trans kr a) _ b
    exact ⟨y,g.layer atj,g⟩
  obtain ⟨w,l,u⟩ := Link.choose_right H (U₂.at_bounded j) (U₂.level atj) (U₂.test atj).1
    t.left_values get
  have norm : Levels.Legal V (Truth.tests V) (U₂.L j) (U₂.D j) f w :=
    by
      obtain ⟨_,a,b,c,d',w⟩ := d.2.2.1
      exact ⟨l,a,b,u.eq_domain (t.reverse.eq_domain c),d',w⟩
  obtain ⟨k,g,s⟩ := PacketTower.succ H U₂.ord jj
  obtain ⟨y,a,b⟩ := (U₂.step s g).2 _ _ norm
  exact ⟨y,U₂.apply_node jj n c ⟨norm,b⟩ u,use.2⟩

theorem linked (r : Link H P (S.At j) z v) (s : Link H P (L.At j) z w)
    (tr : Head.Trans V L.root) (m : Mem V z L.root) :
    Link H P (Rel S L j) v w := by
  have a : Link H P (fun c x => Mem V c L.root ∧ S.At j c x) z v := by
    obtain ⟨n,l,b,d,k⟩ := r
    refine ⟨n,l,b,d,?_⟩
    intro i e
    obtain ⟨c,u,x,t,q,p,h⟩ := k i e
    exact ⟨c,u,x,t,q,p,entry_in tr m q,h⟩
  exact a.join s (fun c _ _ u v => ⟨c,u.1,u.2,v⟩)

variable (h : Hull S L)
include h

theorem agreement (e : Levels.Through V q i)
    (prior : ∀ j, Mem V j i → Iso S L j) : Agreement S L i := by
  intro z mz
  constructor
  · rintro ⟨x,_,d⟩
    obtain ⟨y,t⟩ := lift_name S L h.small (fun _ a => a) e
      (fun j l _ w _ b => (prior j l).names.to_right w b) mz d
    exact ⟨y,t.1.2.1,t⟩
  rintro ⟨y,_,d⟩
  have m : PacketTower.Below V L.root S.root := h.head.symm ▸ h.small.sub
  obtain ⟨x,t⟩ := lift_name L S h.small m e
    (fun j l _ w _ b => (prior j l).names.to_left w b) mz d
  exact ⟨x,t.1.2.1,t⟩

theorem read_set (ji : Levels.Through V q j) (iso : Iso S L j)
    (uv : Rel S L j u v)
    (desc : Description V (S.L j) (S.D j) (S.T j) f r x)
    (desc' : Description V (L.L j) (L.D j) (L.T j) f s y)
    (p : Link H P (Rel S L j) r s) :
    Mem V u x ↔ Mem V v y := by
  have mv := uv.left ji
  have mw := uv.right ji
  obtain ⟨_,_,_,_,_,w⟩ := desc.1
  have read := h.tarski ji iso w
  constructor
  · intro e
    obtain ⟨_,a,l,b,t⟩ := (desc.2 u).mp e
    obtain ⟨a',l',d⟩ := (L.test ji).1.2.2 _ desc'.1.1 v mw
    exact (desc'.2 v).mpr ⟨mw,a',l',d,(read a l a' l' (p.add b d uv.bound.1 uv.bound.2 uv)).mp t⟩
  intro e
  obtain ⟨_,a,l,b,t⟩ := (desc'.2 v).mp e
  obtain ⟨a',l',d⟩ := (S.test ji).1.2.2 _ desc.1.1 u mv
  exact (desc.2 u).mpr ⟨mv,a',l',d,(read a' l' a l (p.add d b uv.bound.1 uv.bound.2 uv)).mpr t⟩

theorem old_mem (mi : Levels.Through V q i) (ji : Levels.Before V j i) (prev : Iso S L j)
    (uv : Rel S L j u v) (xy : Rel S L i x y) :
    Mem V u x ↔ Mem V v y := by
  obtain ⟨z,m,a,b⟩ := xy
  have past (e : Early H z j) : Mem V u x ↔ Mem V v y :=
    (prev.pair uv (show Rel S L j x y from ⟨z,m,⟨a.1,e⟩,b.1,e⟩)).2
  rcases a.2 with p|⟨k,l,f,_,r,_,t⟩
  · exact past (.inl p)
  rcases ji.2 _ l with p|rfl
  · exact past ((t.early a.1.1).mpr p)
  obtain ⟨_,s,e,w⟩ := a.1.application t
  obtain ⟨_,s',e',w'⟩ := b.1.application t
  exact h.read_set (.inl (mi.down S.ord ji.1)) prev uv e.2.2 e'.2.2
    (linked w w' h.small.trans (t.down h.small.trans m).2.2)

end Hull
#print axioms Hull.lift_name
#print axioms Hull.agreement
#print axioms Hull.read_set
#print axioms Hull.old_mem
end GapStudy.GapNext

