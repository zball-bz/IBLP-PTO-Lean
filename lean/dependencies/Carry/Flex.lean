import Carry.Union

/-!
Moving the quota from natural numbers to one-band round ranks.
A physical block boundary C i separates the preceding reserve from
the following one. A g is the last live cell of reserve g, including
one fixed baseline cell. Suffix cells may remain as unused space.
-/
namespace OneY.PairPTO.Window.Relax.Clock
open Price (old liftPrice)
open Neighbour (Good Near)
open Budget (Track S tile)
variable {r B b d n m c u k i x y z a p l q j t v : ℕ} {D E : Scores} {M P : Price}
  {C A : ℕ → ℕ}

def pointer (C A : ℕ → ℕ) (a t : ℕ) := if t=0 then C a else A (a+1)

def topAt (B b x : ℕ) := (B+2)*x+b

structure Strip (C A : ℕ → ℕ) (n : ℕ) (M P : Price) : Prop where
  pin : ∀ {x j}, x<n → j<C 0 → j<P j (C x)
  pos : ∀ {x y}, x≤y → y<n → 0<M x y → A 0<P (C x) (C y)
  pair : ∀ {x y t}, x≤y → y<n → M x y=x+1 → C x≤t → t<C (x+1) → t≤C y →
      t<P t (C y)
  read : ∀ {a x y t}, a≤x → x≤y → y<n → M a x=a+1 → t≤1 → a+t<M x y →
      pointer C A a t<P (C x) (C y)

structure Flex (C A : ℕ → ℕ) (r n : ℕ) (D E : Scores) : Prop where
  mono : StrictMono C
  src : Good r n D
  tgt : Good r (C n) E
  bands : ∀ {i}, i<r → Strip C A n (D i) (E i)
  last : ∀ {x y}, x≤y → y<n → D r x y ≤ E r (C x) (C y)

theorem shift_zero (B : ℕ) : S B 0=B+1 := by simp [S]
theorem shift_next (B x : ℕ) : S B (x+1)=S B x+(B+2) := by
  unfold S;rw [Nat.mul_add,Nat.mul_one];omega
theorem top_next (B b x : ℕ) : topAt B b (x+1)=S B x+(b+1) := by
  unfold topAt S;rw [Nat.mul_add,Nat.mul_one];omega
theorem pointer_eq (B b a t : ℕ) :
    pointer (S B) (topAt B b) a t=S B a+tile b t := by
  unfold pointer tile;rw [top_next];split <;> omega

theorem unfoldTrack (h : Track B b r n D E) : Flex (S B) (topAt B b) r n D E := by
  refine ⟨Budget.mono B,h.src,h.tgt,?_,h.last⟩
  intro i l
  have w := h.bands l
  refine ⟨fun e z => w.pin e (by rw [shift_zero] at z;omega),?_,?_,?_⟩
  · intro x y xy yn z
    simpa [topAt] using w.pos xy yn z
  · intro x y t xy yn v l u q
    rw [shift_next] at u
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    exact w.pair xy yn v (by omega) q
  intro a x y t ax xy yn g t1 p
  rw [pointer_eq];exact w.read ax xy yn g t1 p

theorem close (h : Flex C A r n D E) (v : b≤B) (eq : ∀ x, x≤n → C x=S B x)
    (top : ∀ x, x≤n → A x=topAt B b x) : Track B b r n D E := by
  refine ⟨v,h.src,by rw [←eq _ le_rfl];exact h.tgt,?_,?_⟩
  · intro i l
    have w := h.bands l
    refine ⟨?_,?_,?_,?_⟩
    · intro x j xn jn
      rw [←eq _ xn.le];exact w.pin xn (by rw [eq 0 (by omega),shift_zero];omega)
    · intro x y xy yn a
      rw [←eq _ (by omega : x≤n),←eq _ yn.le]
      have p := w.pos xy yn a
      rw [top 0 (by omega)] at p;simpa [topAt] using p
    · intro x y t xy yn a tB p
      rw [←eq _ yn.le]
      exact w.pair xy yn a (by rw [eq _ (by omega)];omega)
        (by rw [eq _ (by omega),shift_next];omega) (by rw [eq _ yn.le];exact p)
    intro a x y t ax xy yn p t1 z
    have b := w.read ax xy yn p t1 z
    rw [eq x (by omega),eq y yn.le] at b
    unfold pointer at b
    rw [eq a (by omega),top _ (by omega)] at b
    rw [←pointer_eq]
    exact b
  intro x y xy yn
  rw [←eq _ (by omega : x≤n),←eq _ yn.le]
  exact h.last xy yn

/-- A physical top action without a split at any logical boundary. -/
def Clear (C : ℕ → ℕ) (n c u : ℕ) := ∀ x, x≤n → C x<c ∨ u<C x

theorem monotone (c u : ℕ) : StrictMono (old c u) := fun _ _ h => Price.old_strict h

theorem carry (w : Price.Valid P m) (cu : c<u) (_un : u<m) (xy : x≤y)
    (yn : y<m) (e : p<P x y) :
    old c u p<Price.copy P c u l (old c u x) (old c u y) :=
  w.preserve cu xy yn e

theorem whole (w : Price.Valid P m) (cu : c<u) (un : u<m) (yn : y<m)
    (ty : t≤y) (h : t<P t y) :
    old c u t<Price.copy P c u u (old c u t) (old c u y) :=
  carry w cu un ty yn h

theorem bridge (w : Price.Valid P m) (cu : c<u) (uy : u<y) (yn : y<m)
    (cz : c≤z) (zu : z<u) (h : z<P z y) (a : u<P u y) (q : c<P c y) :
    z<Price.copy P c u u z (old c u y) := by
  rw [Neighbour.seam cu cz zu (cu.trans uy).le]
  have s := w.same zu uy yn
  unfold liftPrice
  split_ifs <;> omega

theorem segment (w : Price.Valid P m) (cu : c<u) (un : u<m) (yn : y<m)
    (range : b≤y ∨ y=a) (right : b<c ∨ u<b)
    (all : ∀ z, a≤z → z<b → z≤y → z<P z y)
    (ta : old c u a≤t) (tb : t<old c u b)
    (ty : t≤old c u y) :
    t<Price.copy P c u u t (old c u y) := by
  have tn : t<m+(u-c) := ty.trans_lt (Price.old_lt yn)
  rcases Neighbour.splitPoint cu un tn with ⟨ct,tu⟩|⟨z,zm,rfl⟩
  · have ac : a<c := by unfold old at ta;split at ta <;> omega
    have ub : u<b := by unfold old at tb;split at tb <;> omega
    by_cases uy : u<y
    · exact bridge w cu uy yn ct tu (all _ (by omega) (by omega) (by omega))
        (all _ (by omega) ub uy.le) (all _ ac.le (by omega) (by omega))
    exact False.elim (by unfold old at ty;split at ty <;> omega)
  have az := Neighbour.before ta
  have zb := (monotone c u).lt_iff_lt.mp tb
  have zy := Neighbour.before ty
  exact whole w cu un yn zy (all _ az zb zy)

end OneY.PairPTO.Window.Relax.Clock

namespace OneY.PairPTO.Window.Relax.Clock
open Price (old)
variable {r n c u p : ℕ} {D E : Scores} {C A : ℕ → ℕ}

theorem oldTop {x y k} (cu : c<u) (kr : k≤r) (xy : x≤y) :
    update r E c u k p r (old c u x) (old c u y)=E r x y := by
  rw [update,if_neg (Nat.lt_irrefl r),Scores.copy]
  rw [Score.copy_old cu xy,Score.updated_above kr]

theorem grow (h : Flex C A r n D E) (cu : c<u) (un : u<C n)
    (pc : 0<c) (pays : p<E r c u) (aside : Clear C n c u) :
    Flex (old c u ∘ C) (old c u ∘ A) r n D (update r E c u r p) := by
  have q := h.tgt.next cu un le_rfl pays
  have e : old c u (C n)=C n+(u-c) := Price.old_of_ge (cu.trans un).le
  refine ⟨(monotone c u).comp h.mono,h.src,by rw [Function.comp_apply,e];exact q,?_,?_⟩
  · intro i hi
    have m := h.tgt.2.1 hi
    have g := h.bands hi
    rw [update,if_pos hi,Prices.copy,Prices.cap,if_pos hi]
    refine ⟨?_,?_,?_,?_⟩
    · intro x j xn l
      have xy := h.mono.monotone (Nat.zero_le x)
      exact segment (a:=0) (b:=C 0) m cu un (h.mono xn) (Or.inl xy)
        (aside 0 (by omega)) (fun _ _ l _ => g.pin xn l)
        (by unfold old;split <;> omega) l
        (l.le.trans ((monotone c u).monotone xy))
    · intro x y xy yn p
      exact carry m cu un (h.mono.monotone xy) (h.mono yn) (g.pos xy yn p)
    · intro x y t xy yn ax l b v
      have a : C (x+1)≤C y ∨ C y=C x := by
        rcases xy.eq_or_lt with d|d
        · exact .inr (d ▸ rfl)
        exact .inl (h.mono.monotone d)
      exact segment m cu un (h.mono yn) a (aside _ (by omega))
        (fun _ => g.pair xy yn ax) l b v
    intro a x y t ax xy yn eq t1 v
    have z := carry (l:=u) m cu un (h.mono.monotone xy) (h.mono yn)
      (g.read ax xy yn eq t1 v)
    unfold pointer at *
    split_ifs at * <;> exact z
  intro x y xy yn
  simp only [Function.comp_apply]
  rw [oldTop cu le_rfl (h.mono.monotone xy)]
  exact h.last xy yn

#print axioms grow
end OneY.PairPTO.Window.Relax.Clock
