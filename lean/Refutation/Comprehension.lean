import Refutation.Guard
import ThreeSort.Tower

/-! To validate an existential comprehension axiom it suffices to allocate
an output after some extension at each starting stage. -/
namespace GapStudy.Refutation.Worlds
open OneY.PairPTO.ACA.Second Function ThreeSort Tagged
variable {S : Site} (M : Worlds S) {w : S.W} {σ : ℕ → M.Val w}
  {a : M.Args w}

def DefinesN (p : Full) (a : M.Args w) (x : M.R.D w) :=
  ∀ ⦃v⦄ (f : S.Hom w v) (y : M.N.D v),
  M.lower.app y (M.R.map f x) ↔ M.full ((M.move f a).number y) p

def DefinesR (p : Full) (a : M.Args w) (x : M.F.D w) :=
  ∀ ⦃v⦄ (f : S.Hom w v) (y : M.R.D v),
  M.upper.app y (M.F.map f x) ↔ M.full ((M.move f a).real y) p

def GivesN (p : Full) := ∀ ⦃w⦄ (a : M.Args w),
  ∃ v, ∃ f : S.Hom w v, ∃ x, M.DefinesN p (M.move f a) x

def GivesR (p : Full) := ∀ ⦃w⦄ (a : M.Args w),
  ∃ v, ∃ f : S.Hom w v, ∃ x, M.DefinesR p (M.move f a) x

theorem answerN {p : Full} {x : M.R.D w}
    (e : M.Match (freeSlots (depth p+1)) σ a (width p)) (h : M.DefinesN p a x) :
    M.lang.force σ (body .num p) := by
  apply M.lang.add (x:=Val.r x)
  rw [Language.force,M.tag_iff (by decide),update_self]
  refine ⟨rfl,?_⟩
  rw [KindIndex,M.sortedN]
  intro v f y
  rw [M.lang.both]
  intro u g
  have z := free_fresh (depth p+1)
  have j := ((e.change z (by omega : 0 < depth p+1+2) (.r x)).keep f).change z
    (by omega : depth p+2 < depth p+1+2) (.n y)
  have b := force_code p (z.push .num) ((j.upN (update_self _ _ _)).keep g)
  rw [b,Language.force]
  simp (disch:=omega) only [Fibre.push_apply,update_self,update_of_ne,
    move_number,send]
  simpa only [Fibre.two,move_comp] using! h (S.comp f g) (M.N.map g y)

theorem answerR {p : Full} {x : M.F.D w}
    (e : M.Match (freeSlots (depth p+1)) σ a (width p)) (h : M.DefinesR p a x) :
    M.lang.force σ (body .real p) := by
  apply M.lang.add (x:=Val.c x)
  rw [Language.force,M.tag_iff (by decide),update_self]
  refine ⟨rfl,?_⟩
  rw [KindIndex,M.sortedR]
  intro v f y
  rw [M.lang.both]
  intro u g
  have z := free_fresh (depth p+1)
  have j := ((e.change z (by omega : 0 < depth p+1+2) (.c x)).keep f).change z
    (by omega : depth p+2 < depth p+1+2) (.r y)
  have b := force_code p (z.push .real) ((j.upR (update_self _ _ _)).keep g)
  rw [b,Language.force]
  simp (disch:=omega) only [Fibre.push_apply,update_self,update_of_ne,
    move_real,send]
  simpa only [Fibre.two,move_comp] using! h (S.comp f g) (M.R.map g y)

theorem givesN {p : Full} (t : M.GivesN p) : M.lang.Valid (ca .num p) := by
  intro w σ
  rw [ca,M.lang.imp]
  intro v f z
  obtain ⟨a,e⟩ := M.read z
  apply M.lang.reg
  intro u g
  obtain ⟨j,h,x,b⟩ := t (M.move g a)
  rw [← move_comp] at b
  exact ⟨j,h,M.answerN (e.keep _) b⟩

theorem givesR {p : Full} (t : M.GivesR p) : M.lang.Valid (ca .real p) := by
  intro w σ
  rw [ca,M.lang.imp]
  intro v f z
  obtain ⟨a,e⟩ := M.read z
  apply M.lang.reg
  intro u g
  obtain ⟨j,h,x,b⟩ := t (M.move g a)
  rw [← move_comp] at b
  exact ⟨j,h,M.answerR (e.keep _) b⟩

structure Adequate (r : ℕ) : Prop where
  numbers (p : Low) : M.GivesN (.low p)
  reals (p : Front) : p.level ≤ r → M.GivesR p.full

theorem family {r : ℕ} (h : M.Adequate r) : ∀ p ∈ Family r, M.lang.Valid p := by
  rintro _ (p|⟨p,rfl⟩|⟨p,l,rfl⟩)
  · exact M.shape p
  · exact M.givesN (h.numbers p)
  exact M.givesR (h.reals p l)

#print axioms family
end GapStudy.Refutation.Worlds
