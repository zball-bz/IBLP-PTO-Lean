import YNext.MultiGroup

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings


/-! Sparse restoration of a previous prefix. The prescribed fields
are precisely the entries through a, read through the new address map.
Nonprescribed entries include the price containing the first closure
height. They may be replaced by any legal low witness. -/
def Fields (m : ℕ) (s : B.O) (i : B.N) (f : B.O) :=
  Writes (fun j => listed s j ∧ j≤ i) (fun j => packet (stamp m s j)) f

def CarriesTo (m : ℕ) (s : B.O) (i k : B.N) (f : B.O) :=
  ∀ j, listed s j → j≤ i → stamp m f (φ B.A k j)=stamp m s j

theorem fields (s : B.O) (i : B.N) (m : ℕ) : ∃ f, Fields m s i f := by
  have h : CanWrite (fun j => listed s j ∧ j≤ i) (fun j => packet (stamp m s j)) := by
    intro Y Γ x u a b
    vector_form
  exact h.table (k:=B.A.raw.S i) fun _ v => (lt_next B.A _ _).mpr v.2

theorem Fields.low (w : Fields m s i f) (q : Rich δ) (a : Available (rise δ).rev m s) :
    Low δ f :=
  (Writes.low q w (k:=B.A.raw.S i) (fun _ h => (lt_next B.A _ _).mpr h.2)).mpr
    fun _ e => (ClosedRead.label q.toCore _).mpr (a _ e.1)

theorem Fields.decode (w : Fields m s i f) :
    Restore R (plate j (packet U)) (plate k f) d ↔
      R U d ∧ sheet d=j ∧ CarriesTo m s i k d := by
  simp only [Restore,snd_plate,packet_tag,Claim,sheet_plate]
  refine and_congr_right (fun _ => and_congr_right fun _ => ?_)
  constructor
  · intro h j u l
    exact packet_inj (h j _ (Writes.value w ⟨u,l⟩))
  intro h j u p
  obtain ⟨a,rfl⟩ := (Writes.read w).mp p
  exact congrArg packet (h _ a.1 a.2)

theorem Locked.reselect (l₀ : Locked T R δ) (z : Game T R)
    (a : Available (rise δ).rev m s) (y : (rise δ).rev.Ready U)
    (p : R U d) (w : CarriesTo m s i k d) :
    ∃ f, sheet f=sheet d ∧ Clear T R f ∧ Available (rise δ).rev m f ∧ CarriesTo m s i k f := by
  obtain ⟨v,t⟩ := fields s i m
  have c := ClosedRead.plate_low l₀.rich.toCore (sheet d)
    ((ClosedRead.label l₀.rich.toCore _).mpr y)
  have b₀ := ClosedRead.plate_low l₀.rich.toCore k (t.low l₀.rich a)
  obtain ⟨f,o,e⟩ := l₀.restore _ _ c b₀ ⟨d,t.decode.mpr ⟨p,rfl,w⟩⟩
  obtain ⟨r,g,k⟩ := t.decode.mp e
  have h := ((z.read _ _).mp r).2
  exact ⟨f,g,h,(framed_low l₀.rich h.1).mp o,k⟩

theorem Locked.solo (l₀ : Locked T R δ) (z : Game T R)
    (a : Available (rise δ).rev m s) (y : Lowers δ A C)
    (u : listed s i) (v : stamp m s i=atTop b A 0)
    (p : Single d) (x : Clear T R d) (e : tip B.A (sheet d)=φ B.A k i)
    (w : CarriesTo m s i k d)
    (q : ∀ j, listed s j → j< i → listed d (φ B.A k j) ∧ φ B.A k j<φ B.A k i) :
    ∃ g, sheet g=sheet d ∧ Clear T R g ∧ stamp m g (φ B.A k i)=atTop b C 0 ∧
      ∀ j, listed s j → j< i → stamp m g (φ B.A k j)=stamp m s j := by
  have h := a _ u
  rw [v] at h
  have ready : (rise δ).rev.Ready (atTop b A 1) := h
  have cap : Under (atTop b A 1) d := by
    refine Under.of_last x.1 ?_ (fun t => (p.idle t).elim)
    rw [e,w _ u le_rfl,v]
    exact (next_top b A).incr
  obtain ⟨f,c,o,r,t⟩ := l₀.reselect z a ready ((z.read _ _).mpr ⟨cap,x⟩) w
  have e₁ : tip B.A (sheet f)=φ B.A k i := by rw [c,e]
  have f₀ : stamp m f (tip B.A (sheet f))=atTop b A 0 := by rw [e₁,t _ u le_rfl,v]
  obtain ⟨g,l,h',b'⟩ := (p.same c).compress o z f₀ r y
  refine ⟨g,l.same.trans c,h',e₁ ▸ b',?_⟩
  intro j n j₀
  obtain ⟨j₁,j₂⟩ := q j n j₀
  rw [l.keep _ (by rw [listed,c];exact j₁) (j₂.trans_eq e₁.symm),t _ n j₀.le]

#print axioms Locked.reselect
#print axioms Locked.solo
end
end YNext.Inside.Language.Multi
