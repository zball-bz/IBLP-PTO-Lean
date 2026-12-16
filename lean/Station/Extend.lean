import Station.Drift

/-! An end shift identical on earlier columns changes the target of
every incoming derivation but acts identically on its parameters. -/
namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage

variable {m s i j t u v w k l n x y z : ℕ} {f g F G : Fn} {B E : Book}
  {a b c : Mark m}

theorem Arc.congr_target (d : Move a b) {a' : Mark m} (k : Move a' c)
    (e : a = a') (p : Arc s k) (u : ∀ t, Earlier t a → k.act t=d.act t) :
    ∃ l : Move a c, Arc s l ∧ ∀ t, Earlier t a → l.act t=d.act t := by
  subst a'
  exact ⟨k,p,u⟩

theorem Drift.continues (d : Drift m B E v v n F) (e : i≤F i) (a : top m i ≤ n)
    (p : Front B E v (wall m i-1)) (g : ∀ j, j < i → F j=j) :
    Continues (m+1) (key m B v i) (key m E v (F i)) := by
  have preserve {y : Mark m} (e : Mark.prev y (key m B v i)) :
      y=key m E y.level y.column ∧ Mark.prev y (key m E v (F i)) := by
    obtain ⟨l,b,u,q⟩ := prev_key.mp e
    have k := q.trans (p.back l _).stamp
    exact ⟨k,prev_key.mpr ⟨l,b,by rwa [←p.old _ l],k⟩⟩
  have early {j : ℕ} (l : j < i) :
      key m B v j=key m E v j :=
    (p.low (Nat.le_pred_of_lt (slot_lt l (Nat.le_succ _)))).stamp
  have common {y : Mark m} (l : Mark.same y (key m B v i)) :
      y=key m E v y.column ∧ Mark.same y (key m E v (F i)) := by
    obtain ⟨b,c,h,t⟩ := same_key.mp l
    have k := t.trans (early h)
    exact ⟨k,same_key.mpr ⟨b,c,h.trans_le e,k⟩⟩
  constructor
  · intro r x l
    cases r
    · exact (preserve l).2
    exact (common l).2
  intro j l x y t
  have b := (cell_mono le_rfl (Nat.le_of_lt_succ l)).trans a
  obtain ⟨f,z,o,h⟩ := t.unpack
  rcases prev_or.mp t.prev with u|u
  · have p0 := (prev_key.mp u).1
    have q := d.through z p0 b
    refine Arc.congr_target y _ (preserve u).1 (along u.2.1 t.grade q) ?_
    intro r k
    rcases prev_or.mp k with r'|r'
    · exact (show (forward q.wire).act r=r from if_pos r'.1).trans (o _ r').symm
    change (if r.level<x.level then r else key m E v ((F ∘ f) r.column))=_
    have r0 := z.wire.lower r'.2.2.1
    rw [if_neg (not_lt_of_ge r'.1.ge),Function.comp_apply,g _ r0,h _ r']
    exact (early r0).symm
  have v0 := (same_key.mp u).1
  rw [v0] at z
  have q := d.across z b
  rw [g _ u.2.2.1] at q
  have p1 := (common u).1
  have p2 : Mark.same (key m E v x.column) (key m E v (F i)) :=
    same_spot.mpr ⟨rfl,u.2.1,u.2.2.1.trans_le e⟩
  exact Arc.congr_target y _ p1 (Station.across u.2.1 t.grade q p2) (fun _ r => (t.same u _ r).symm)

theorem Drift.rack (d : Drift m B E v w n F) (r : Rack m B v g k)
    (b : top m (g k) ≤ n) (e : F 0=0) : Rack m E w (F ∘ g) k where
  first := by
    have p := d.across r.first ((top_mono (r.le (Nat.zero_le _) le_rfl)).trans b)
    rw [e] at p
    exact p
  step _ l := d.across (r.step _ l) ((top_mono (r.le l le_rfl)).trans b)

#print axioms Drift.continues
end GapStudy.Station
