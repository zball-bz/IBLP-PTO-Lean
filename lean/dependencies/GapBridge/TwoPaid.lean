import GapBridge.TwoTail
import GapBridge.YTopRank
import GapBridge.LastBand

/-!
In the width-two initial table every top payment takes place at the
final consecutive pair. It uses an extra copy of the rightmost point.
After the first trim all remaining top scores off the diagonal vanish.
-/
namespace OneY.PairPTO.Two
open Scores
variable {D E F : Scores} {s n m l i k j x y p c u : ℕ} {e : ℕ → ℕ}

def Only (s n : ℕ) (D : Scores) : Prop :=
  ∀ {x y}, x < y → y < n → 0 < D s x y → x+1=y ∧ y+1=n

def Zero (s n : ℕ) (D : Scores) : Prop :=
  ∀ {x y}, x < y → y < n → 0 < D s x y → False

theorem Only.copy (H : Only s n D) (cu : c < u) (hu : u < n)
    (k' : k≤s) (r : k<s ∨ j=0) :
    Only s (n+(u-c)) (D.copy c u k j) := by
  intro x y xy hy h
  rw [Capped.top_copy xy cu k' r] at h
  split at h
  · obtain ⟨_,_⟩ := H xy (by omega) h
    omega
  split at h
  · obtain ⟨_,_⟩ := H (by omega) (by omega) h
    omega
  split at h
  · omega
  obtain ⟨_,_⟩ := H (by omega) (by omega) h
  omega

theorem Zero.copy (H : Zero s n D) (cu : c < u) (hu : u < n) (ks : k<s) :
    Zero s (n+(u-c)) (D.copy c u k j) := by
  intro x y xy hy h
  rw [Capped.top_copy xy cu ks.le (.inl ks)] at h
  split at h
  · exact H xy (by omega) h
  split at h
  · exact H (by omega) (by omega) h
  split at h
  · omega
  exact H (by omega) (by omega) h

def Supply (s p : ℕ) (D : Scores) : Prop :=
  ∀ l, ∃ N E e, Prepare s N Scores.initial (p+2+l) E e ∧
    ∀ i, i<s → Extra (p+1) (D i) (E i)

structure Ready (s p : ℕ) (D : Scores) : Prop where
  last : Only s (p+2) D
  full : ∀ i, i<s → EndPair p (D i)
  reserve : Supply s p D

theorem Ready.initial : Ready s 0 Scores.initial :=
  ⟨fun {_ _} a b _ => by omega,fun _ _ => ⟨rfl,rfl⟩,
    fun l => ⟨_,_,_,.refl,fun _ _ => Extra.initial _⟩⟩

theorem Ready.step (a : Ready s p D) (v : D.Valid (s+1) (p+2))
    (cu : c<u) (hu : u<p+2) (hk : k<s+1) (r : k<s ∨ j=0)
    (pay : j+1 ≤ D k c u) :
    Ready s (p+(u-c)) (D.copy c u k j) := by
  refine ⟨?_,fun i hi => (a.full i hi).step (v.layer (by omega)) cu hu,?_⟩
  · have q : Only s (p+2+(u-c)) (D.copy c u k j) := Only.copy a.last cu hu (by omega) r
    rw [show p+2+(u-c) = p+(u-c)+2 by omega] at q
    exact @q
  · intro l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with eq|lt
    · subst k
      obtain ⟨e1,e2⟩ := a.last cu hu (by omega : 0 < D s c u)
      have ec : c=p := by omega
      have eu : u=p+1 := by omega
      subst c u
      obtain ⟨N,E,f,q,t⟩ := a.reserve (l+1)
      rw [show p+(p+1-p)+2+l = p+2+(l+1) by omega]
      rw [show p+(p+1-p) = p+1 by omega]
      exact ⟨N,E,f,q,fun i hi => (a.full _ hi).extend (v.layer (by omega)) (t i hi) hi⟩
    · obtain ⟨N,E,f,q,t⟩ := a.reserve l
      have pay' : j+1 ≤ E k c u := by
        rw [← Extra.common (t k lt) cu.le hu]
        exact pay
      have full := q.step cu (by omega) lt pay'
      rw [show p+2+l+(u-c)=p+(u-c)+2+l by omega] at full
      refine ⟨N,_,_,full,fun i hi => ?_⟩
      rw [show p+(u-c)+1 = p+1+(u-c) by omega]
      exact Extra.copy (t i hi) (v.layer (by omega)) cu (Nat.le_of_lt_succ hu)

theorem ready (p : Prepare (s+1) 2 Scores.initial n D e) :
    ∃ x, n=x+2 ∧ Ready s x D := by
  induction p with
  | refl => exact ⟨0,rfl,.initial⟩
  | @step m D e c u k j p cu hu hk pay ih =>
    obtain ⟨x,rfl,a⟩ := ih
    have v := p.valid (initial_valid _ _)
    have rule : k<s ∨ j=0 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with eq|lt
      · subst k
        obtain ⟨z,hz,h⟩ := IBLP02.Cap.inherit_top p hu
        have b := (v.layer hk).strict cu hu
        have l : Scores.initial s z z ≤ 2 := hz
        omega
      · exact .inl lt
    exact ⟨x+(u-c),by omega,a.step v cu hu hk rule pay⟩

theorem first (q : Round (s+1) 2 Scores.initial m D) :
    ∃ N E, Scores.Round s N Scores.initial m E ∧ Zero s m D ∧ PrefixEq s m D E := by
  obtain ⟨n,F,e,p,l,rfl⟩ := q
  obtain ⟨x,rfl,a⟩ := ready p
  obtain ⟨N,E,f,k,t⟩ := a.reserve 0
  refine ⟨N,E,⟨_,_,_,k,l,rfl⟩,?_,?_⟩
  · intro u v uv vm pos
    obtain ⟨_,h⟩ := a.last uv (by omega) pos
    omega
  · intro i u v h uv vm
    exact Extra.common (t _ h) uv (by omega)

theorem quiet (p : Prepare (s+1) n D m F e)
    (z : Zero s n D) (q : PrefixEq s n D E) :
    ∃ G, Prepare s n E m G e ∧ Zero s m F ∧ PrefixEq s m F G := by
  induction p with
  | refl => exact ⟨_,.refl,z,q⟩
  | @step m F f c u k j p cu hu hk pay ih =>
    obtain ⟨G,g,a,b⟩ := ih
    have ks : k<s := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|l
      · exact (a cu hu (by omega)).elim
      · exact l
    have ps : j+1 ≤ G k c u := by rw [← b ks cu.le hu]; exact pay
    refine ⟨_,g.step cu hu ks ps,a.copy cu hu ks,?_⟩
    intro i x y l xy byn
    have m' : Match m (F i) (G i) := fun x y => b l x y
    exact agree_copy m' cu hu xy byn

theorem project (z : Zero s n D) (q : PrefixEq s n D E) (p : Round (s+1) n D m F) :
    ∃ G, Round s n E m G ∧ Zero s m F ∧ PrefixEq s m F G := by
  obtain ⟨w,H,f,p,h,rfl⟩ := p
  obtain ⟨G,t,a,b⟩ := quiet p z q
  exact ⟨_,⟨_,_,_,t,h,rfl⟩,fun l e => a l (e.trans h),fun i l e => b i l (e.trans h)⟩

#print axioms first
#print axioms project
end OneY.PairPTO.Two
