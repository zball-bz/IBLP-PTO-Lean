import ReplayBlock.Address

/-! Equality of truncated keys allows a local diagrammatic assertion
to be used for a marker naming the same position on a different path. -/
namespace GapStudy.Station
open Refutation Refutation.Lineage YNext.Tower
variable {m i j n s u v l x y : ℕ} {B E : Book} {a b c : Mark m} {D : Layout m} {f : Fn}

structure Seen (B : Book) (l : ℕ) (a : Mark m) : Prop where
  same : a=key m B a.level a.column
  atMost : a.level≤l
  length : top m a.column ≤ (B a.level).stop

namespace Seen
theorem keyAt (p : u≤l) (q : top m i≤(B u).stop) :
    Seen B l (key m B u i) := ⟨rfl,p,q⟩

theorem prev (d : Seen B l a) (h : Earlier b a) : Seen B l b := by
  have t := Eq.mp (congrArg (Earlier b) d.same) h
  have e := at_coord t
  refine ⟨coordinates t,e.level.trans d.atMost,?_⟩
  rcases e.2 with ⟨r,v⟩|⟨r,v⟩
  · exact (Nat.lt_of_succ_lt v).le
  rw [r]
  exact (top_mono v.le).trans d.length

theorem prior (d : Seen B l a) (h : Prior b a) : Seen B l b :=
  h.elim (by rintro rfl;exact d) d.prev

theorem same_info (d : Seen B l a) (h : Mark.same b a) :
    b=key m B a.level b.column := by
  have e := d.prev (b:=b) ⟨true,h⟩
  exact e.same.trans (by rw [h.1])

theorem old_info (d : Seen B l a) (h : Mark.prev b a) :
    peak m b.column < (B b.level).stop :=
  (prev_key.mp (Eq.mp (congrArg (Mark.prev b) d.same) h)).2.2.1

end Seen

abbrev Plot (D : Layout m) (B : Book) (t : ℕ) :=
  ∀ s, s≤t → (D.dest B (D.level s)).stop=span m (D.cols B s) (B s).stop

abbrev SentEdge (D : Layout m) (B : Book) (s u i v j : ℕ) (f : Fn) :=
  Edge m (D.dest B) s (D.level u) (D.cols B u i) (D.level v) (D.cols B v j)
    (grow (D.cols B u) (D.cols B v) f)

structure Routing (D : Layout m) (B : Book) (l : ℕ) : Prop where
  old : ∀ s, s<D.base → B s=D.caller s
  stop : Plot D B l
  edges ⦃s u i v j : ℕ⦄ ⦃f : Fn⦄ : Edge m B s u i v j f →
    v≤l → cell m j s≤(B v).stop → SentEdge D B s u i v j f

namespace Routing
variable (h : Routing D B l)
include h

theorem image (e : Seen B l a) :
    D.image a = key m (D.dest B) (D.level a.level) (D.cols B a.level a.column) :=
  (congrArg D.image e.same).trans (D.image_key h.old e.length)

theorem maps (e : Seen B l a) {i : Bool} (b0 : (lineages m).prior i b a) :
    (lineages m).prior i (D.image b) (D.image a) := by
  rw [h.image e,h.image (e.prev (b:=b) ⟨i,b0⟩)]
  have q : 0<b.column := Mark.available (a:=b) (b:=a) ⟨i,b0⟩
  have t := q.trans_le ((D.cols B b.level).grows b.column)
  cases i with
  | false =>
    change Mark.prev b a at b0
    apply prev_spot.mpr
    rw [h.stop _ (b0.1.le.trans e.atMost),←span_peak]
    exact ⟨D.level_mono b0.1,t,inc_scaled _ _ (e.old_info b0)⟩
  | true =>
    change Mark.same b a at b0
    rw [b0.1] at t ⊢
    exact same_spot.mpr ⟨rfl,t,(D.cols B _).lt b0.2.2.1⟩

theorem through (e : Seen B l a) (h' : Through m B s u i a.level a.column f) (p : s≤m) :
    Through m (D.dest B) s (D.level u) (D.cols B u i) (D.level a.level)
      (D.cols B a.level a.column) (grow (D.cols B u) (D.cols B a.level) f) :=
  fun _ t => h.edges (h' _ t) e.atMost ((cell_mono le_rfl (t.trans p)).trans e.length)

theorem on (w : v≤l) (p : top m j ≤ (B v).stop)
    (d : Move (key m B u i) (key m B v j)) (z : Arc s d) :
    ∃ e : Move (D.image (key m B u i)) (D.image (key m B v j)), Arc s e ∧
      ∀ x, Earlier x (key m B u i) → e.act (D.image x) = D.image (d.act x) := by
  have a := Seen.keyAt w p
  have b := a.prev z.prev
  obtain ⟨f,t,o,g⟩ := z.on
  have q := h.through a t z.grade
  have r := h.image b
  rw [r,h.image a]
  have y := Mark.available z.prev
  refine ⟨_,along (y.trans_le ((D.cols B _).grows _)) z.grade q,?_⟩
  intro x e
  have g' := b.prev e
  rcases prev_or.mp e with t0|t0
  · rw [o x t0]
    exact (along (y.trans_le ((D.cols B _).grows _)) z.grade q).early (D.image x)
      (by have p := h.maps b (i:=false) t0; rw [r] at p; exact p)
  obtain ⟨l,d0,f0,z0⟩ := same_key.mp t0
  have p1 : top m (f x.column) ≤ (B v).stop := (top_mono (t.wire.lower f0).le).trans p
  have p0 : top m x.column ≤ (B u).stop := by
    have b := g'.length
    rwa [l] at b
  rw [show d.act x = key m B v (f x.column) from (congrArg d.act z0).trans (g x.column d0 f0),
    show D.image x=key m (D.dest B) (D.level u) (D.cols B u x.column) from
      (congrArg _ z0).trans (D.image_key h.old p0),D.image_key h.old p1]
  change (if D.level u<D.level u then _ else
    key m (D.dest B) _ (grow _ _ f (D.cols B u x.column))) = _
  rw [if_neg (Nat.lt_irrefl _),grow_base]
  rfl

theorem covers (e : Seen B l a) : Covers D.image a := by
  refine ⟨fun _ p _ _ t => h.maps (e.prior p) t,?_⟩
  intro y p j z d v
  have y0 := e.prior p
  have z0 := y0.prev v.prev
  obtain ⟨U,i,B0⟩ := z
  obtain ⟨V,k,B1⟩ := y
  have h1 := z0.same
  have h2 := y0.same
  change (⟨U,i,B0⟩ : Mark m)=key m B U i at h1
  change (⟨V,k,B1⟩ : Mark m)=key m B V k at h2
  have f1 : B0 = _ := congrArg Mark.book h1
  have f2 : B1 = _ := congrArg Mark.book h2
  dsimp only [key] at f1 f2
  subst B0 B1
  exact h.on (u:=U) (i:=i) (v:=V) (j:=k) y0.atMost y0.length d v

end Routing
end GapStudy.Station
