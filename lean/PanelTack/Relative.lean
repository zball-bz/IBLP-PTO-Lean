import PanelTack.Path

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem receipt_quiet (A : World) (s k t x y : A.N) :
    Receipt A s k t → on A s x → on A s y → x≤y → shut A s x y →
      shut A t (φ A k x) (φ A k y) := by
  refine strong4 (F:=fun A s k t x y => Receipt A s k t → on A s x → on A s y → x≤y → shut A s x y →
      shut A t (φ A k x) (φ A k y))
    (by intros;route_form) A s k t x ?_ y
  intro y ih h a d l c
  rcases l.eq_or_lt with rfl|l
  · exact fun _ _ z b => (z.not_ge b).elim
  have p := (zero_bound _ _).trans_lt l
  have e := h.src.1.stem.parent _ d p
  have b := ih _ e.lt h a e.left (h.src.1.stem.tight _ _ _ e a l) (c.sub le_rfl e.lt.le)
  exact b.join ((h.move d p).cont (c y d l le_rfl))

theorem receipt_fixed (A : World) (s k t y i : A.N) :
    Receipt A s k t → Ray A s y y i → y<base A k → Ray A t y y (φ A k i) := by
  refine strong4 (F:=fun A s k t y i => Receipt A s k t → Ray A s y y i → y<base A k → Ray A t y y (φ A k i))
    (by intros;route_form) A s k t y ?_ i
  intro i ih d r l
  rcases d.cap.eq_or_lt with eq|m
  · obtain ⟨n,a,h⟩ := r.active
    have m := (d.src.1.stem.below n).trans_eq eq.symm
    have z : Ray A t (rho A s i) (e A s i) (φ A k i) := d.small.relay i n m a
    rcases r.cases d.src.1 with g|⟨_,p0⟩
    · rw [g] at z;exact z.relax h
    have f := d.src.1.link _ n a
    have u := (d.hotBelow i n a m).1
    have e := d.single f.source
      (d.narrow f.source.right ((zero_bound _ _).trans_lt f.source.lt) u)
    rw [d.verified.old u] at e
    have q := ih _ f.pLt d p0 l
    rw [←e.qeq] at q
    exact q.join (z.relax h) d.out.1
  exact (d.old m).fixedRay r l


namespace Receipt
variable (d : Receipt A s k t)
include d

theorem quiet (a : on A s x) (g : on A s y) (l : x≤y) (c : shut A s x y) :
    shut A t (φ A k x) (φ A k y) := receipt_quiet _ _ _ _ _ _ d a g l c

theorem fixedRay (r : Ray A s y y i) (l : y<base A k) :
    Ray A t y y (φ A k i) := receipt_fixed _ _ _ _ _ _ d r l

theorem tipHot : hot A t (tip A t) ↔ hot A s (tip A s) := by
  rcases d.cap.eq_or_lt with e|e
  · exact (d.root e).2.2.2.1
  exact (d.old e).tipHot

theorem tipRho (h : hot A s (tip A s)) :
    rho A t (tip A t)=φ A k (rho A s (tip A s)) := by
  rcases d.cap.eq_or_lt with e|e
  · have l := d.src.1.stem
    have a := (d.hotBelow _ l.top h ((l.below l.top).trans_eq e.symm)).2
    rw [d.verified.old a]
    exact (d.root e).2.2.2.2 (d.tipHot.mpr h)
  exact (d.old e).tipRho h

theorem tip_eq : tip A t=φ A k (tip A s)+width A k s t (tip A s) := by
  rcases d.cap.eq_or_lt with e|e
  · rw [(d.root e).2.2.1]
    by_cases h : hot A s (tip A s)
    · have l := d.src.1.stem
      have y := (d.src.1.link _ l.top h).dest d.src.1
      have a := (d.hotBelow _ l.top h ((l.below l.top).trans_eq e.symm)).2
      rw [width_hot h,d.narrow y.1 y.2.1 a,add_zero]
    rw [width_cold h,add_zero]
  exact (d.old e).track.tip

theorem cold (e : ¬hot A s (tip A s)) : tip A t=φ A k (tip A s) := by
  rw [d.tip_eq,width_cold e,add_zero]
theorem warm (e : hot A s (tip A s)) : tip A t=φ A k (tip A s)+midLen A k s t (rho A s (tip A s)) := by
  rw [d.tip_eq,width_hot e]

theorem lastShut : shut A t (φ A k (tip A s)) (tip A t) := by
  intro j m l h
  rcases d.cap.eq_or_lt with e|e
  · exact (l.not_ge (h.trans_eq (d.root e).2.2.1)).elim
  by_cases z : hot A s (tip A s)
  · have r := d.old e
    rw [d.tip_eq] at h
    obtain ⟨i,rfl⟩ := add_extra _ _ _ l.le
    have p : 0 < i := by
      exact lt_of_le_of_ne (zero_bound A i) (fun q => l.ne (by rw [←q,add_zero]))
    exact ((r.track.pass _ d.src.1.stem.top r.last z).new i p (reflect_order _ _ _ _ h)).1
  exact (l.not_ge (h.trans_eq (d.cold z))).elim

theorem startHot (h : φ A k (tip A s)<tip A t) : hot A t (φ A k (tip A s)) := by
  rcases d.cap.eq_or_lt with e|e
  · exact (h.ne (d.root e).2.2.1.symm).elim
  have r := d.old e
  exact r.firstHot d.src.1.stem.top r.last
    (of_not_not (fun z => h.ne (d.cold z).symm))

#print axioms fixedRay
#print axioms lastShut
end Receipt

end
end GapStudy.ThreeSort.Local.Arith.Moves
