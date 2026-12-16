import YNext.TreeTrace

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)

theorem Sound.roof (p : Sound F K) (h : x<F.width) (m : K< i) : F.limit.coeff i=0 := by
  obtain ⟨t,b,_,_,u⟩ := end_below (x:=⟨x,h⟩) (p.first h) (p.bounded h (p.first h))
  obtain ⟨d,q,v⟩ := p.follow h b
  have z : bump t d=F.limit :=
    v.next.resolve_left (fun a => (Row.lt_bump _ _).not_ge (u _ a (p.bounded h a)))
  rw [←z,Row.coeff_bump_high (q.trans_lt m),p.height h b m]

theorem Sound.short (p : Sound F K) (h : x<F.width) (v : In F x a) (l : bump a d<F.limit) :
    d≤K := by
  by_contra! q
  have t : F.limit<bump a d := by
    apply Row.lt_iff.mpr
    refine ⟨d,fun i g => ?_,?_⟩
    · rw [p.roof h (q.trans g),Row.coeff_bump_high g,p.height h v (q.trans g)]
    rw [p.roof h q,Row.coeff_bump_at]
    omega
  exact t.not_ge l.le

theorem Push.master (p₀ : Push F K c a l) :
    In (extend F c a l) c s ↔ In F c s ∨ s=bump a l := by
  have h : Branch F c a c := .inl rfl
  rw [info]
  constructor
  · rintro (⟨_,e⟩|⟨t,v,e⟩)
    · exact .inl (e.symm ▸ p₀.room.leaf)
    rcases lt_trichotomy t a with z|rfl|z
    · rw [before z] at e;exact .inl (e ▸ v)
    · rw [act h,skip_at] at e;exact .inr e.symm
    rw [unchanged (p₀.room.stop v z)] at e;exact .inl (e ▸ v)
  rintro (v|rfl)
  · rcases lt_trichotomy s a with z|rfl|z
    · exact .inr ⟨_,v,before z⟩
    · exact .inl ⟨h,rfl⟩
    exact .inr ⟨_,v,unchanged (p₀.room.stop v z)⟩
  exact .inr ⟨_,p₀.room.leaf,(act h).trans (skip_at _ _)⟩

theorem Push.source_fixed (p₀ : Push F K c a l) (t : In F c s) (v : s≠a) :
    move F c a l c s=s := by
  rcases lt_or_gt_of_ne v with b|b
  · exact before b
  exact unchanged (p₀.room.stop t b)

theorem Push.source_edge (p₀ : Push F K c a l) (t : In F c s) :
    (extend F c a l).arrow s c y ↔ F.arrow s c y := by
  by_cases u : s=a
  · subst s;exact ⟨head,held⟩
  have e := p₀.source_fixed t u
  exact ⟨fun v => former (e.symm ▸ v),fun v => e ▸ longer v⟩

theorem Push.echo (_p : Push F K c a l) :
    (extend F c a l).arrow (bump a l) c y ↔ F.arrow a c y := by
  have h : Branch F c a c := .inl rfl
  have b : move F c a l c a=bump a l := (act h).trans (skip_at _ _)
  rw [←b];exact ⟨former,longer⟩

theorem Sound.complete (p : Sound F K) (h : x<F.width) (t : In F x s)
    (v : bump s d<F.limit) (n : ¬In F x (bump s d)) :
    ∃ a, Push F K x a d ∧ bump a d=bump s d := by
  obtain ⟨a,b,l,w,m⟩ := end_below (x:=⟨x,h⟩) t (Row.lt_bump s d)
  have e := equal_jump l w
  obtain ⟨j,_,z⟩ := p.follow h b
  have k : d<j := by
    by_contra! g
    have r := (Row.bump_mono_exponent a g).trans_eq e
    rcases z.next with y|y
    · rcases r.lt_or_eq with q|q
      · exact (Row.lt_bump _ _).not_ge (m _ y q)
      exact n (q ▸ y)
    exact v.not_ge (y.symm.trans_le r)
  exact ⟨a,⟨p,h,z.toTail.lower k,(Row.bump_mono_exponent a k).trans (z.bound p.toOrdered h)⟩,e⟩

#print axioms Sound.complete
#print axioms Push.source_edge
end
end YNext.TreeBook
