import Carry.Refund

/-! On and above the diagonal, a sufficiently wide counter
has exactly two possible behaviours. If the counter is spent
even once, the residual joint rank is below its starting rank. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Ordinal
open scoped Ordinal
variable {r n m H K t : ℕ} {D E : Scores} {f : ℕ → ℕ}
  {I : Type} {L : I → I → Prop} {s : I} {α : Ordinal.{0}} {P Q : ℕ × Scores}

theorem plus_le (hp : 0<H) (hk : K≤H) {a : Meter.State I}
    (w : Acc (Meter.move L r) a)
    (h : Acc L a.1) (z : Acc (Neighbour.move r) a.2)
    (bound : h.rank≤fixed r (H+2))
    (path : step r a.2 (start (K+2)) ∨ a.2=start (K+2)) :
    w.rank ≤ fixed r (H+2)+z.rank := by
  induction w with
  | intro u g ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨v,q⟩
    have a := Meter.proj q
    have m : step r v.2 (start (K+2)) := path.elim (Meter.chain a) (fun e => e ▸ a)
    have w := (Acc.intro u g).inv q
    obtain ⟨b,p,l⟩ := q
    obtain ⟨s,e⟩ := Meter.charge p h
    apply Order.succ_le_iff.mpr
    rcases e with down|⟨eq,no⟩
    · exact (child hp hk m s (down.trans_le bound) w).trans_le le_self_add
    have t : Neighbour.move r v.2 u.2 := ⟨_,no,l⟩
    exact (ih v ⟨_,p,l⟩ s (z.inv t) (eq.le.trans bound) (.inl m)).trans_lt
      (add_lt_add_right (z.rank_lt_of_rel t) _)

theorem ceiling_bound (hp : 0<H) (hk : K≤H) (h : Acc L s)
    (b : h.rank≤fixed r (H+2)) :
    Meter.rank L r (K+2) s ≤ fixed r (H+2)+fixed r (K+2) := by
  have p := plus_le hp hk (Meter.access (L:=L) (acc r (K+2)) s)
    h (Neighbour.access (acc r (K+2))) b (.inr rfl)
  exact p.trans_eq (congrArg (fixed r (H+2)+·) (Neighbour.same r (K+2)))

theorem overflow (hp : 0<H) (hk : K≤H) (l : fixed (r+1) (H+2)<cost (r+1) (K+2)) :
    Meter.entry (r+1) (K+2) (H+2)=fixed (r+1) (H+2)+fixed (r+1) (K+2) :=
  le_antisymm (ceiling_bound hp hk (accTest (acc (r+1) (H+2))) le_rfl) (excess r H K l)

theorem ordinary (l : cost (r+1) (K+2)≤fixed (r+1) (H+2)) :
    Meter.entry (r+1) (K+2) (H+2)=cost (r+1) (K+2) :=
  le_antisymm Meter.full ((min_eq_left l).symm.le.trans (Meter.minimum r (K+2) H))

theorem fork (r : ℕ) (hp : 0<H) (hk : K≤H) :
    Meter.entry (r+1) (K+2) (H+2) =
      if cost (r+1) (K+2)≤fixed (r+1) (H+2) then cost (r+1) (K+2)
      else fixed (r+1) (H+2)+fixed (r+1) (K+2) := by
  split
  · exact ordinary (by assumption)
  exact overflow hp hk (lt_of_not_ge (by assumption))

theorem nonzero (r n : ℕ) : 0<fixed r (n+1) := by
  rw [finite]
  exact lt_of_le_of_lt zero_le (roundRank_strict (Nat.zero_lt_succ r) (Nat.lt_succ_self n))

theorem equal (r K H : ℕ) :
    Meter.entry (r+1) (K+2) (H+2)=fixed (r+1) (H+2) ↔
      cost (r+1) (K+2)=fixed (r+1) (H+2) := by
  constructor
  · intro e
    apply le_antisymm _ (e.ge.trans Meter.full)
    by_contra! big
    have d := excess _ _ _ big
    have q := add_lt_add_right (nonzero (r+1) (K+1)) (fixed (r+1) (H+2))
    rw [add_zero] at q
    exact q.not_ge (d.trans e.le)
  intro l
  exact (ordinary l.le).trans l

theorem allOverflow (r : ℕ) :
    ceiling (r+1) ≠ seedRank (r+3) ↔
      ∃ K, ∀ H, K≤H → 0<H →
        Meter.entry (r+1) (K+2) (H+2)=fixed (r+1) (H+2)+fixed (r+1) (K+2) := by
  constructor
  · intro h
    obtain ⟨n,b⟩ := Meter.alternative h
    have e := (b (n+2) (by omega)).1
    rw [Meter.settle] at e
    refine ⟨n,fun H l p => overflow p l (lt_of_lt_of_le ?_ (le_of_not_gt e))⟩
    rw [finite];exact roundRank_lt _ _
  rintro ⟨K,q⟩ h
  have e := (Meter.criterion _).mp h (K+2)
  rw [Meter.settle,←guarded] at e
  obtain ⟨m,b⟩ := Ordinal.lt_iSup_iff.mp e
  let H := K+m+1
  have d : cost (r+1) (K+2)<fixed (r+1) (H+2) := b.trans (by
    rw [finite,finite];apply roundRank_strict;unfold H;omega)
  exact ((Meter.cross _ _ _).mpr d).not_ge ((q H (by unfold H;omega) (by unfold H;omega)).symm ▸
    (show fixed (r+1) (H+2) ≤ fixed (r+1) (H+2)+fixed (r+1) (K+2) from le_self_add))

#print axioms overflow
#print axioms fork
#print axioms equal
#print axioms allOverflow
end OneY.PairPTO.Window.Relax.Pocket
