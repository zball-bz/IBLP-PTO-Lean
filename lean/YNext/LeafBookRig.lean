import YNext.LeafBookGrant
import YNext.TreeFloor

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}
variable {S T V m p q : ℕ} {g h : ℕ→Row} {U : Row} {t₀ : Fin F.width} {w₀ : Fin G.width}

def Tagged (D : Ledger F r n M) (p : ℕ) := ∃ i t, D.Uses i t ∧ t.val=p

structure Packet (D : Ledger F r n M) (S : ℕ) (g : Row) (a : Fin F.width) where
  X : ℕ
  Y : ℕ
  U : Row
  setup : Bundle F K r g a.val X Y U
  stop : Y<S
  before : ∀ ⦃z⦄, D.Tagged z → a.val<z → Y<z

structure Fleet (D : Ledger F r n M) (S m : ℕ) (g : ℕ→Row) : Prop where
  pos : 0<K
  marked : m<n
  room : Room F K S
  disc : D.Disciplined
  gear : ∀ ⦃x⦄, x<n → Gear F K S (D.C x).val (g x)
  mark : ∀ ⦃x⦄, x≤m → F.arrow 2 (D.C x).val S

structure Rig (D : Ledger F r n M) (S m : ℕ) (g : ℕ→Row) : Prop extends Fleet D S m g where
  pack : ∀ ⦃x t⦄, D.Uses x t → Nonempty (Packet D S (g x) t)

theorem semantic (D : Ledger F r n M) (v : x<n) : D.Uses x (D.C x) := ⟨v,.inl rfl⟩
theorem real (D : Ledger F r n M) (v : x<n) : D.Tagged (D.C x).val :=
  ⟨x,_,D.semantic v,rfl⟩

theorem Uses.tag (h : D.Uses x t₀) : D.Tagged t₀.val := ⟨_,_,h,rfl⟩

theorem Packet.lt (q : Packet D S U t₀) : t₀.val<S :=
  q.setup.left.trans (q.setup.right.trans q.stop)

theorem Packet.feed (p : Fleet D S m g) (h : D.Uses x t₀) (q : Packet D S (g x) t₀) :
    F.arrow (g x) (D.C x).val q.X :=
  (p.gear h.1).full ((Fin.le_def.mp (p.disc.lo h)).trans_lt q.setup.left) (q.setup.right.trans q.stop)

theorem Fleet.strict (p : Fleet D S m g) (l : x<y) (u : y<n) : g x<g y :=
  (p.gear (l.trans u)).strict p.room.strict p.pos (p.gear u) (D.pos l u)

theorem Rig.earlier (p : Rig D S m g) (h : D.Uses x t₀) : t₀.val<S :=
  (p.pack h).elim (fun t => t.lt)

theorem Rig.refresh (p : Rig D S m g) {E : Ledger F r n M}
    (u : E.Disciplined) (e : D.Refresh E) : Rig E S m g := by
  refine ⟨⟨p.pos,p.marked,p.room,u,?_,?_⟩,?_⟩
  · rw [e.C];exact p.gear
  · rw [e.C];exact p.mark
  intro x t a
  obtain ⟨v⟩ := p.pack (e.reuse a)
  refine ⟨v.X,v.Y,v.U,v.setup,v.stop,?_⟩
  rintro z ⟨_,_,q,rfl⟩ l
  exact v.before (e.reuse q).tag l

theorem Fleet.lo (p : Fleet D S m g) (w : x<n) : (D.C x).val<S := (p.gear w).early

#print axioms Rig.refresh
end
end YNext.TreeBook.Table.Ledger
