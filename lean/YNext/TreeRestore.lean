import YNext.TreeFocus

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

/-! Repair every incoming coordinate in finitely many edits. A local
edit does not change the set of demands at its own column. No bound
on future cut histories is used. -/
open Row (bump)

def demands (F : Frame) (K c : ℕ) : Finset Row :=
  ((Finset.range c).biUnion fun x =>
    ((F.leaves x).filter (fun a => F.arrow a x c)).biUnion fun a =>
      (Finset.range (K+1)).image (bump a)).filter (·<F.limit)

def missing (F : Frame) (K c : ℕ) := demands F K c \ F.leaves c

def Full (F : Frame) (c : ℕ) :=
  ∀ ⦃x a d⦄, F.arrow a x c → bump a d<F.limit → In F c (bump a d)

theorem demand_iff (p : Sound F K) :
    t∈demands F K c ↔ ∃ x a d, F.arrow a x c ∧ bump a d<F.limit ∧ bump a d=t := by
  simp only [demands,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,_,a,⟨_,u⟩,d,_,rfl⟩,e⟩
    exact ⟨x,a,d,u,e,rfl⟩
  rintro ⟨x,a,d,h,t,rfl⟩
  obtain ⟨b,e,g,_⟩ := p.shape h
  exact ⟨⟨x,b,a,⟨g,h⟩,d,Nat.lt_succ_of_le (p.short (b.trans e) g t),rfl⟩,t⟩

theorem Push.demands (p₀ : Push F K c a l) :
    TreeBook.demands (extend F c a l) K c=TreeBook.demands F K c := by
  ext t
  rw [demand_iff p₀.sound,demand_iff p₀.base]
  constructor
  · rintro ⟨x,s,d,h,z,e⟩
    exact ⟨x,s,d,(p₀.frozen (p₀.shape h).1).mp h,z,e⟩
  rintro ⟨x,s,d,h,z,e⟩
  exact ⟨x,s,d,(p₀.frozen (p₀.base.shape h).1).mpr h,z,e⟩

theorem normalize_one {F : Frame} (p : Sound F K) (h : c<F.width) :
    ∃ G, Nonempty (Edits K c F G) ∧ Full G c := by
  by_cases m : (missing F K c).Nonempty
  · obtain ⟨t,b⟩ := m
    obtain ⟨e,n⟩ := Finset.mem_sdiff.mp b
    obtain ⟨x,s,d,v,z,rfl⟩ := (demand_iff p).mp e
    obtain ⟨a,q,w⟩ := p.complete h (p.shape v).2.2.2 z n
    have u : missing (extend F c a d) K c ⊂ missing F K c := by
      unfold missing
      rw [q.demands]
      constructor
      · intro r f
        obtain ⟨k,l⟩ := Finset.mem_sdiff.mp f
        exact Finset.mem_sdiff.mpr ⟨k,fun t => l (q.master.mpr (.inl t))⟩
      intro g
      exact (Finset.mem_sdiff.mp (g b)).2 (q.master.mpr (.inr w.symm))
    have l := Finset.card_lt_card u
    obtain ⟨G,⟨s⟩,t⟩ := normalize_one q.sound h
    exact ⟨_,⟨Edits.thenDo (.step le_rfl q) s⟩,t⟩
  refine ⟨F,⟨.refl p⟩,?_⟩
  intro x a d e v
  by_contra w
  exact m ⟨_,Finset.mem_sdiff.mpr ⟨(demand_iff p).mpr ⟨x,a,d,e,v,rfl⟩,w⟩⟩
termination_by (missing F K c).card

theorem Full.later (m : Full F c) (e : Edits K n F G) (l : c<n) : Full G c := by
  intro x a d h p
  have b := (e.carry.target.shape h).1
  rw [e.earlier (b.trans l)] at h
  rw [e.carry.limit] at p
  rw [In,e.same l];exact m h p

theorem normalize {F : Frame} (p : Sound F K) (n : ℕ) (e : ∀ j, j<n → Full F j) :
    ∃ G, Nonempty (Edits K n F G) ∧ Strict G K := by
  by_cases h : n<F.width
  · obtain ⟨G,⟨t⟩,v⟩ := normalize_one p h
    have b (j) (l : j<n+1) : Full G j :=
      (Nat.lt_succ_iff.mp l).lt_or_eq.elim (fun q => (e _ q).later t q) (fun q => q.symm ▸ v)
    have size := t.width
    obtain ⟨H,⟨s⟩,w⟩ := normalize t.carry.target (n+1) b
    exact ⟨_,⟨t.thenDo (s.weaken (Nat.le_succ n))⟩,w⟩
  exact ⟨_,⟨.refl p⟩,p,fun _ y _ _ a => e y ((p.shape a).2.1.trans_le (le_of_not_gt h)) a⟩
termination_by F.width-n
decreasing_by omega

#print axioms normalize_one
#print axioms normalize
end
end YNext.TreeBook
