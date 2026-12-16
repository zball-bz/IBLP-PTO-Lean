import Stamps.Resume

/-! Return for the induction case. The spare group immediately to
the left is saved with an identity connection. Subsequent changes
transport that connection before the low return is performed. -/
namespace GapStudy.Refutation
open Scale Lineage ThreeSort ThreeSort.Arithmetic.Primitive
variable {C : Scale} {T : Lineage} {m : ℕ}

theorem Lineage.Change.real_eq {a b : T.A} {f g : T.Change a b}
    (e : ∀ x, T.Old x a → f.act x = g.act x) (X : T.Real a) : f.name X = g.name X := by
  apply Subtype.ext
  obtain ⟨_|⟨z,k,p,n,r,s⟩,h⟩ := X
  · rfl
  have j (x) (u : T.Prev x z) : f.act x = g.act x := by
    obtain ⟨i,t⟩ := u
    exact e x (below_old t h.1)
  have t := fun l => Label.congr (h.2.1 l) j
  have u := fun l => Label.congr (h.2.2 l) j
  change Label.change _ (.born z k p n r s) = Label.change _ (.born z k p n r s)
  rw [Label.change,Label.change,e _ h.1,funext t,funext u]

namespace Atlas
variable {D : Atlas C T m} {x y w v : C.G.W} (h : D.Operations)
include h

theorem Operations.restore (q : Presented) (f : C.G.Hom w x) (j : C.G.Hom w y)
    (s : D.stored x y) (p : T.Here (D.key x) (D.key y))
    (e : ∀ z, T.Old z (D.key w) → (D.send f).act z = (D.send j).act z)
    (g : C.G.Hom y v) (X : T.Real (D.key w)) (n : ℕ) :
    ∃ u, ∃ k : C.G.Hom x u, C.pay x ≤ C.pay u ∧
      (D.store q).Carries (w:=v) (v:=u)
        (.member n ((D.send g).name ((D.send j).name X))) (.member n ((D.send k).name ((D.send f).name X))) := by
  let F := D.send f
  let G := D.send g
  let P := G.sub (ahead p)
  have o := G.prior p
  obtain ⟨z,t,b,d,l,r,a⟩ := (h.maps g).marks.2 s (.inl rfl) (ahead p) (Change.ident _) (D.link_id _)
  obtain ⟨u,k,c,_,g',e',a'⟩ := h.gate d (.inl (D.point t)) o l r
  let Y := P.name (F.name X)
  have l1 : (inc o).name Y = G.name ((D.send j).name X) := by
    have t := Change.real_eq (f:=(F.thenDo P).thenDo (inc o)) (g:=(D.send j).thenDo G)
      (fun z q => congrArg G.act (e z q)) X
    simpa only [Change.name_comp] using! t
  have l2 : g'.name Y = (D.send (C.G.comp t k)).name (F.name X) := by
    rw [Change.name_eq _ (D.comp t k)]
    change g'.name (P.name (F.name X)) = _
    rw [← Change.name_comp]
    refine Change.name_eq _ ?_ _
    intro i u
    change g'.act (G.act i) = (D.send k).act ((D.send t).act i)
    have i' := (D.send t).prev u
    have i' := Eq.mpr (congrArg (T.Prev ((D.send t).act i)) (D.point t)) i'
    exact (congrArg g'.act (a i u).symm).trans (a' _ i').symm
  have r := e'.member h q (j:=inc o) rfl n Y
  rw [l1,l2] at r
  exact ⟨_,C.G.comp t k,b.trans c,r⟩

theorem Operations.series (q : Presented) : (D.store q).Series := by
  intro s
  obtain ⟨d,l⟩ := h.groups s
  refine ⟨d,?_⟩
  intro w X b n
  obtain ⟨v,f,c,r⟩ := l w b n
  refine ⟨v,f,c,?_⟩
  intro i t u g
  obtain ⟨z,k,e,p⟩ := h.restore q (f (i+1)) (f i) (r _ t).1 (r _ t).2.1 (r _ t).2.2 g X (i+1)
  exact ⟨z,k,(c _ t).trans e,p⟩

def Operations.realize (h : D.Operations) {β : Ordinal.{0}} (l : D.clock.below β) (q : Presented) :
    Realization m β q :=
  Storage.realize (h.moves q) l (h.series q) (D.external q) h.allocate

theorem Operations.bound (l : D.clock.below (IBLP.Shift.R (Fragments.point m))) :
    Fragments.B reading (Tagged.T (m+1)) (Fragments.point m) :=
  upper fun q _ => ⟨h.realize l q⟩

#print axioms Operations.restore
#print axioms Operations.bound
end Atlas
end GapStudy.Refutation
