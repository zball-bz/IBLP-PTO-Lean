import Carry.Reflect

/-!
Minimality of the concrete window schedule. The crossing relation
is forced by the two positive conclusions of a reflection, weakening,
and same-price transitivity.
-/
namespace OneY.PairPTO.Window
open Price

def Admits (r H i p : ℕ) := i<r+1 ∧ (i<r ∨ p<H)

structure Model (r H : ℕ) (X : Type) (L : X → X → Prop) where
  edge : ℕ → X → X → X → Prop
  init : ℕ → X
  start : ∀ {a b}, a < b → b < H+2 → L (init a) (init b)
  base : ∀ {i p}, Admits r H i p → p≤H → edge i (init p) (init H) (init (H+1))
  trans : ∀ {x y z}, L x y → L y z → L x z
  less : ∀ {i p q x y}, L p q → edge i q x y → edge i p x y
  steps : ∀ {i p x y z}, edge i p x y → edge i p y z → edge i p x z
  answer : ∀ (f : ℕ → X) (c u k t : ℕ), H≤c → c<u →
    (∀ p, p<H → f p=init p) → (∀ a b, a<b → b≤u → L (f a) (f b)) →
    Admits r H k t → t≤c → edge k (f t) (f c) (f u) →
    ∃ g : ℕ → X, (∀ a b, a<b → b<u → L (g a) (g b)) ∧
      (∀ a, a<u → L (g a) (f c)) ∧ (∀ a, a<c → g a=f a) ∧
      (∀ i p x y, Admits r H i p → H≤x → p≤x → x<y → y<u →
          edge i (f p) (f x) (f y) → edge i (g p) (g x) (g y)) ∧
      (∀ i p x, Admits r H i p → H≤x → p≤x → x<u →
          (i<k ∨ i=k ∧ p<t) → edge i (f p) (f x) (f u) → edge i (g p) (g x) (f c))

namespace Model
variable {r H n c u k t i p x y z : ℕ} {X : Type} {L : X → X → Prop}
  {A : Model r H X L} {M : Prices} {f g : ℕ → X}

structure Carries (A : Model r H X L) (M : Prices) (n : ℕ) (f : ℕ → X) : Prop where
  pins : ∀ p, p<H → f p=A.init p
  sorted : ∀ {x y}, x<y → y<n → L (f x) (f y)
  reads : ∀ {i p x y}, Admits r H i p → H≤x → x<y → y<n →
      p+1≤M i x y → A.edge i (f p) (f x) (f y)

theorem initial (A : Model r H X L) :
    Carries A Prices.full (H+2) A.init := by
  refine ⟨fun _ _ => rfl, A.start, ?_⟩
  intro i p x y a b d e h
  unfold Prices.full at h
  rw [show x=H by omega,show y=H+1 by omega]
  exact A.base a (by omega)

def insertAt (f g : ℕ → X) (c u x : ℕ) :=
  if x<u then g x else f (x-(u-c))

theorem stays (fix : ∀ a, a<c → g a=f a) (cu : c<u) (x : ℕ) :
    insertAt f g c u (old c u x)=f x := by
  unfold insertAt old
  split <;> split <;> first | omega | exact fix _ (by omega) | congr 1;omega

theorem orderly (orig : Carries A M n f) (cu : c<u)
    (inc : ∀ a b, a<b → b<u → L (g a) (g b)) (endp : ∀ a, a<u → L (g a) (f c))
    (xy : x<y) (yn : y<n+(u-c)) :
    L (insertAt f g c u x) (insertAt f g c u y) := by
  unfold insertAt
  split <;> split
  · exact inc _ _ xy (by assumption)
  · by_cases e : y-(u-c)=c
    · rw [e];exact endp _ (by assumption)
    exact A.trans (endp _ (by assumption)) (orig.sorted (by omega) (by omega))
  · omega
  exact orig.sorted (by omega) (by omega)

theorem kept (orig : Carries A M n f) (v : M.Valid (r+1) n)
    (gate : H≤c) (cu : c<u) (fix : ∀ a, a<c → g a=f a)
    (inc : ∀ {a b}, a<b → b<n+(u-c) → L (insertAt f g c u a) (insertAt f g c u b))
    (ad : Admits r H i p) (hx : H≤x) (xy : x<y) (yn : y<n)
    (h : p+1≤liftPrice c u (M i x y)) :
    A.edge i (insertAt f g c u p) (f x) (f y) := by
  obtain ⟨l,b⟩ := ad
  have val := (v.layer l).bound xy yn
  have nz : M i x y≠0 := by intro z;rw [z] at h;simp [liftPrice] at h
  let q := M i x y-1
  have e : M i x y=q+1 := by unfold q;omega
  have sub : p≤old c u q := by rw [e,liftPrice_succ] at h;omega
  by_cases early : p<c
  · have pq : p≤q := by unfold old at sub;split at sub <;> omega
    rw [insertAt,if_pos (by omega : p<u),fix _ early]
    exact orig.reads ⟨l,b⟩ hx xy yn (by omega)
  have rq : Admits r H i q := by
    exact ⟨l,Or.inl (b.resolve_right (by omega))⟩
  have raw := orig.reads rq hx xy yn e.ge
  have after := stays fix cu q
  rcases sub.eq_or_lt with e|d
  · rwa [e,after]
  apply A.less _ raw
  conv => rhs; rw [←after]
  exact inc d (old_lt (by omega))

theorem extend (m : Carries A M n f) (v : M.Valid (r+1) n)
    (gate : H≤c) (cu : c<u) (un : u<n) (ad : Admits r H k t) (pay : t+1≤M k c u) :
    ∃ h, Carries A (Prices.copy M c u k t) (n+(u-c)) h ∧ ∀ x, h (old c u x)=f x := by
  have lim := (v.layer ad.1).bound cu un
  obtain ⟨g,inc,ep,fix,inner,out⟩ := A.answer f c u k t gate cu m.pins
    (fun _ _ h b => m.sorted h (by omega)) ad (by omega) (m.reads ad gate cu un pay)
  have ord : ∀ {a b}, a<b → b<n+(u-c) → L (insertAt f g c u a) (insertAt f g c u b) :=
    fun x y => orderly m cu inc ep x y
  refine ⟨insertAt f g c u,⟨?_,ord,?_⟩,stays fix cu⟩
  · intro p l
    rw [insertAt,if_pos (by omega : p<u),fix _ (by omega),m.pins _ l]
  intro i p x y ok hx xy yn h
  by_cases yu : y<u
  · rw [Prices.copy,copy_internal yu] at h
    have b := (v.layer ok.1).bound xy (yu.trans un)
    simp only [insertAt,if_pos yu,if_pos (xy.trans yu),if_pos (by omega : p<u)]
    exact inner i p x y ok hx (by omega) xy yu (m.reads ok hx xy (by omega) h)
  let Y := y-(u-c)
  have cy : c≤Y := by unfold Y;omega
  have oldy : old c u Y=y := by rw [old_of_ge cy];unfold Y;omega
  have same : insertAt f g c u y=f Y := by rw [←oldy,stays fix cu]
  have back {a b} (ha : H≤a) (ab : a<b) (bn : b<n) (q : p+1≤liftPrice c u (M i a b)) :=
    kept m v gate cu fix ord ok ha ab bn q
  have yl : Y<n := by unfold Y;omega
  by_cases outside : x<c ∨ u≤x
  · let Z := if x<c then x else x-(u-c)
    have oldx : old c u Z=x := by unfold Z old;split_ifs <;> omega
    have az : H≤Z := by unfold Z;split_ifs <;> omega
    have zy : Z<Y := by unfold Z Y;split_ifs <;> omega
    rw [←oldx,←oldy,Prices.copy,(v.layer ok.1).copy_old cu zy.le yl] at h
    rw [←oldx,same,stays fix cu]
    exact back az zy yl h
  have ux : x<u := by omega
  have cx : c≤x := by omega
  rw [Prices.copy,Price.copy,if_neg yu,if_neg (not_lt_of_ge cx),if_pos ux,seam] at h
  obtain ⟨⟨price,oldedge⟩,third⟩ := le_min_iff.mp h |>.imp_left le_min_iff.mp
  have early : i<k ∨ i=k ∧ p<t := by
    unfold Prices.cap at price
    split_ifs at price <;> omega
  have px := (v.layer ok.1).bound ux un
  have front := out i p x ok hx (by omega) ux early (m.reads ok hx ux un oldedge)
  have start : A.edge i (insertAt f g c u p) (insertAt f g c u x) (f c) := by
    rwa [insertAt,insertAt,if_pos ux,if_pos (show p<u by omega)]
  rw [same]
  rcases cy.eq_or_lt with e|z
  · rw [←e];exact start
  exact A.steps start (back gate z yl third)

#print axioms extend
end Model
end OneY.PairPTO.Window
