import YNext.Redress

/-! Moving any finite, ordered support yields an actual original
board of the same form, with every graph reconstructed exactly. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t u : Board} {k₀ : Block} {g h : Graph}

variable {L K : ℕ→Tag r}

theorem before_group (t : Chart S f) (a : Moved S f C M) (b : Moved S f D N)
    (e : C.Before D) : M.Before N := by
  rw [Cluster.Before,←a.high,←b.low]
  exact t.strict _ (a.mem _) _ (b.mem _) e

namespace Same
variable {x y z u v : Tag r}

theorem unique (a : Same S f u v) (b : Same S f u x) : v=x := by
  have z := a.owner.unique b.owner
  have t := a.role.unique b.role
  have j := a.real.symm.trans b.real
  have e := a.band.symm.trans b.band
  cases x;cases v;congr

theorem eq (a : Same S f u v) (b : Same S f x y) (e : u=x) : v=y := by
  subst x;exact a.unique b

theorem order (t : Chart S f) (a : Same S f u v) (b : Same S f x y) (e : u.Before x) :
    v.Before y := by
  rcases e with l|⟨p,h⟩
  · exact .inl (before_group t a.owner b.owner l)
  have r : v.owner=y.owner := a.owner.unique (by rw [p];exact b.owner)
  refine .inr ⟨r,?_⟩
  rw [←a.band,←b.band]
  rcases h with h|⟨h,o,g⟩
  · exact .inl h
  right;refine ⟨h,o,?_⟩
  rcases g with q|⟨q,c,d⟩
  · exact .inl (a.role.before b.role t q)
  exact .inr ⟨a.role.unique (by rw [q];exact b.role),a.real.symm.trans c,b.real.symm.trans d⟩

theorem alter (a : Same S f u v) (b : Moved S f D N) :
    Same S f (Tag.send u.owner D u) (Tag.send v.owner N v) := by
  rw [Tag.swap (u:=u) rfl,Tag.swap (u:=v) rfl]
  exact ⟨b,a.band,a.role,a.real⟩

theorem fee (a : Same S f u v) (t : Chart S f) (i : Fin 4) :
    (u.fee i).map f=v.fee i := by
  rw [Tag.fee,Tag.fee,a.band]
  exact a.role.fee t _
end Same

def Rename (s : Board) (L K : ℕ→Tag r) (S : Finset (Name r 4)) (f : Name r 4→Name r 4) :=
  ∀ i, s.on i → Same S f (L i) (K i)

namespace Written
variable (w : Written s L) (c : Chart S f)
include w c

theorem adjusted (a : Rename s L K S f) : Tones s K := by
  refine ⟨fun i m => (a i m).real.symm.trans (w.real _ m),?_,?_,?_,?_,?_⟩
  · intro i j e v
    exact Same.order c (a _ e.left) (a _ e.right) (w.red e.left e.right e.lt v)
  · intro i j e v
    exact (a _ e.left).eq (a _ e.right) (w.tones.blue i j e v)
  · intro i m z
    exact before_group c (a _ (w.live.link m z).fromSource.right).owner (a i m).owner
      (w.jump _ m z)
  · intro i m z
    have q := w.live.link m z
    have b := a _ q.fromSource.left
    have u := w.source m z
    have v : (K (s.p i)).owner=(K (s.e i)).owner :=
      b.owner.unique (by rw [u];exact (a _ q.fromSource.right).owner)
    rw [←v]
    exact (b.alter (a _ m).owner).eq (a _ m) (by rw [u,w.data m z])
  intro i j e z
  have p := (a _ (w.live.link e.left z).fromSource.right).alter (a _ e.left).owner
  exact (w.next e z).imp (p.eq (a _ e.right)) (Same.order c p (a _ e.right))

theorem recolor (a : Rename s L K S f) : Written (repaint s K) K :=
  (w.adjusted c a).written w

omit w in
theorem mapping (q : ∀ i, s.on i → In (L i) S) : ∃ K, Rename s L K S f := by
  have u (i : ℕ) : ∃ v, s.on i → Same S f (L i) v := by
    by_cases g : s.on i
    · obtain ⟨v,h⟩ := c.relocate (q i g);exact ⟨v,fun _ => h⟩
    exact ⟨L i,fun p => (g p).elim⟩
  choose K v using u
  exact ⟨K,v⟩

theorem lower_owners (q : ∀ i, s.on i → In (L i) S) :
    ∃ K, Rename s L K S f ∧ Written (repaint s K) K ∧ SameForm s (repaint s K) := by
  obtain ⟨K,e⟩ := mapping c q
  exact ⟨K,e,w.recolor c e,Paint.form _ _⟩
end Written

#print axioms Written.lower_owners
end
end YNext.Rates
