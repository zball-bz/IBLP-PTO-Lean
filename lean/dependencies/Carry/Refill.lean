import Carry.Repack

/-! Inserting a fresh head before every old head gives a one-unit
allowance and leaves all of the fresh private games intact. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Budget (S Track tile)
variable {r n m c u k i j x y z p l q t v : ℕ} {D E F G : Scores}
  {f a : ℕ → ℕ} {P Q : ℕ × Scores}

theorem inherited (a : Good r m D) (ir : i<r) (xy : x<y) (yz : y<z) (zn : z<m)
    (p : x<D i x y) (q : y<D i y z) : x<D i x z := by
  have s := (a.2.1 ir).same xy yz zn
  omega

structure Batch (r n m : ℕ) (V E : Scores) (Q : ℕ × Scores) (f a : ℕ → ℕ) : Prop where
  link : Map r (S 0 n) m V E f
  lo : ∀ x, x≤n → ∀ y, y<2*x → f y<a x
  hi : ∀ x, x≤n → a x<f (2*x)
  bank : ∀ x, x≤n → Fund r m E (a x) (f (2*x)) Q
  incoming : ∀ x, x≤n → ∀ i, i<r → a x<E i (a x) (f (2*x))

theorem Loaded.batch (h : Loaded r n m F E P Q (n+1) f) :
    ∃ a, Batch r n m F E Q f a := by
  classical
  have pick : ∀ x, ∃ t, x≤n → (∀ y, y<2*x → f y<t) ∧ t<f (2*x) ∧
          Fund r m E t (f (2*x)) Q ∧ ∀ i, i<r → t<E i t (f (2*x)) := by
    intro x
    by_cases xn : x≤n
    · obtain ⟨t,q⟩ := h.ready xn (by omega)
      exact ⟨t,fun _ => q⟩
    exact ⟨0,fun l => False.elim (xn l)⟩
  let a := fun x => Classical.choose (pick x)
  have H (x) (l : x≤n) := Classical.choose_spec (pick x) l
  exact ⟨a,h.link,fun x l => (H x l).1,fun x l => (H x l).2.1,fun x l => (H x l).2.2.1,
    fun x l => (H x l).2.2.2⟩

theorem Batch.sorted (b : Batch r n m F E Q f a) : StrictMono (braid n f a) :=
  braid_mono b.link.mono a b.hi b.lo

theorem Batch.big (b : Batch r n m F E Q f a) (h : Track 0 0 r n D F) :
    Bank r 1 1 n m D E Q (pull r E b.sorted) (braid n f a) := by
  have map := projection b.sorted ((third a f le_rfl).trans_le b.link.stop) b.link.tgt
  have old := b.link
  refine ⟨⟨le_rfl,h.src,map.src,?_,?_⟩,map,?_⟩
  · intro i ir
    have w := h.bands ir
    have paid (x) (xn : x<n) : f 0<E i (f 0) (f (S 0 x)) :=
      old.read ir (Nat.zero_le _) (Budget.SL.mpr xn) (w.pin xn le_rfl)
    refine ⟨?_,?_,?_,?_⟩
    · intro x j xn j1
      rw [low _ ir,third _ _ xn.le]
      have l := paid _ xn
      rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
      · rw [show 0=3*0 by rfl,first a f (Nat.zero_le n)]
        exact inherited old.tgt ir (b.hi 0 (Nat.zero_le _))
          (old.mono (by unfold S;omega : 2*0<S 0 x)) (old.inside (Budget.SL.mpr xn))
          (b.incoming 0 (Nat.zero_le _) i ir) l
      rw [show 1=3*0+1 by rfl,second _ _ (Nat.zero_le n)]
      exact l
    · intro x y xy yn p
      rw [low _ ir,third _ _ (xy.trans yn.le),third _ _ yn.le,show 1=3*0+1 by rfl,
        second _ _ (Nat.zero_le n)]
      exact old.read ir (Budget.SE.mpr xy) (Budget.SL.mpr yn) (w.pos xy yn p)
    · intro x y t xy yn anc t1 l
      rw [low _ ir,third _ _ yn.le]
      by_cases t0 : t=0
      · subst t
        rw [Nat.add_zero,third _ _ (xy.trans yn.le)]
        exact old.read ir (Budget.SE.mpr xy) (Budget.SL.mpr yn)
          (w.pair xy yn anc (Nat.zero_le 1) ((Budget.SE (B:=0)).mpr xy))
      have v : x+1≤y := by unfold S at l;omega
      have lt : 2*(x+1)<S 0 y := by unfold S;omega
      have q : 2*(x+1)<F i (2*(x+1)) (S 0 y) := by
        rw [show 2*(x+1)=S 0 x+1 by unfold S;omega]
        exact w.pair xy yn anc le_rfl (by unfold S;omega)
      have d := old.read ir lt.le (Budget.SL.mpr yn) q
      rcases (show t=1 ∨ t=2 by omega) with rfl | rfl
      · rw [show S 1 x+1=3*(x+1) by unfold S;omega,first _ _ (v.trans yn.le)]
        exact inherited old.tgt ir (b.hi _ (v.trans yn.le)) (old.mono lt)
          (old.inside (Budget.SL.mpr yn)) (b.incoming _ (v.trans yn.le) i ir) d
      rw [show S 1 x+2=3*(x+1)+1 by unfold S;omega,second _ _ (v.trans yn.le)]
      exact d
    intro j x y t jx xy yn anc t1 val
    have d := old.read ir (Budget.SE.mpr xy) (Budget.SL.mpr yn)
      (w.read jx xy yn anc t1 val)
    rw [low _ ir,third _ _ (xy.trans yn.le),third _ _ yn.le]
    unfold tile at d ⊢
    split_ifs at d ⊢
    · rw [Nat.add_zero,third _ _ (jx.trans (xy.trans yn.le))]
      exact d
    have small := h.src.1 ir.le xy yn
    have jn : j+1≤n := by omega
    rw [show S 1 j+(1+1)=3*(j+1)+1 by unfold S;omega,second _ _ jn,
      show 2*(j+1)=S 0 j+(0+1) by unfold S;omega]
    exact d
  · intro x y xy yn
    rw [last,third _ _ (xy.trans yn.le),third _ _ yn.le]
    exact le_min ((h.src.1 le_rfl xy yn).trans (Nat.succ_le_succ ((Budget.mono 1).id_le x)))
      ((h.last xy yn).trans (old.top (Budget.SE.mpr xy) (Budget.SL.mpr yn)))
  intro x xn
  rw [show slot 1 x=3*x by rfl,first _ _ xn,third _ _ xn]
  obtain ⟨g,w⟩ := b.bank x xn
  have d := old.mono (by unfold S;omega : 2*x<S 0 x)
  exact ⟨g,w.fits,w.lo,w.hi.trans d.le,(old.mono.monotone (Budget.SE.mpr xn)).trans old.stop,
    fun _ l => w.edge l⟩

theorem Safe.refill (h : Safe r n m D E P) (step : test r Q P) :
    ∃ z G V f, Kept r m E z G ∧ Bank r 1 1 n z D G Q V f := by
  obtain ⟨V,f,b⟩ := h
  have u : Loaded r n m V E P Q 0 f :=
    ⟨b.link,fun _ l _ => b.fund l,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨_,_,_,k,p⟩ := u.all step le_rfl
  obtain ⟨_,w⟩ := p.batch
  exact ⟨_,_,_,_,k,w.big b.model⟩

#print axioms Safe.refill
end OneY.PairPTO.Window.Relax.Pocket
