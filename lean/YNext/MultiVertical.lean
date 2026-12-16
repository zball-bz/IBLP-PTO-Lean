import YNext.MultiStored
import YNext.MultiInduction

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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}
variable {δ : Hull.Gate B} {a b c : Ord B}

open Hull (Core Low Rich)

def Vertical (R : Table B (m+1)) (δ : Hull.Gate B) (U : Moment B (m+1)) :=
  U.owner≤δ.val → ∀ s d, Linked (rise δ) m s d →
    (R U s ↔ R ((rise δ).shiftTime U) d)

theorem view_Vertical (q : Knows B Γ F) (δ : Hull.Gate B) (p : Seen B Γ t₁) :
    Def B.H Γ (fun y => Vertical (F y) δ (t₁ y)) := by
  change Def B.H Γ (fun y => (t₁ y).owner≤δ.val → ∀ s d, Linked (rise δ) m s d →
    (Claim (F y) (t₁ y) s ↔ Claim (F y) ((rise δ).shiftTime (t₁ y)) d))
  vector_game

#print axioms view_Vertical
section
variable (a₀ : Game T R)
  (earlier : ∀ V, V<U → Vertical R δ V) (bound : U.owner≤δ.val)

include a₀ earlier bound

theorem rising_call (p : Fits U s) (q : Linked (rise δ) m s d) (c : Call R s k g) :
    ∃ h, Linked (rise δ) m g h ∧ Call R d k h := by
  have u := p.2.1 _ c.1.1.cut
  have y := (Moment.owner_le u.le).trans bound
  obtain ⟨h,w⟩ := Under.present (a₀.fits c.2) y
  exact ⟨h,w,q.offer w c.1,by rw [q.tags _ c.1.1.cut];exact (earlier _ u y _ _ w).mp c.2⟩

theorem descend (q : Linked (rise δ) m s d) (h₀ : R ((rise δ).shiftTime U) d) : R U s := by
  obtain ⟨w,z⟩ := (a₀.read _ _).mp h₀
  have y := (rise_ok (a:=U.owner) (δ:=δ)).mpr bound
  have p : Fits U s :=
    ⟨q.rev.lawful z.1,by simpa only [y.undo] using q.rev.under z.1 y.next w⟩
  let X := fun s => Fits U s ∧ ∃ d, Linked (rise δ) m s d ∧ Clear T R d
  have x : Internal X := by
    apply a₀.internal
    intro Y Γ u h e
    unfold X
    vector_game
  refine a₀.prove x ⟨p,_,q,z⟩ p ?_ ?_
  · rintro s ⟨_,d,c,r⟩
    rw [Good,←c.same];exact r.good
  rintro s ⟨p,d,q,b⟩ k g c
  obtain ⟨h,t,u⟩ := rising_call a₀ earlier bound p q c
  obtain ⟨l,z,r⟩ := b.play u
  obtain ⟨f,w,e⟩ := q.rev.transfer t.rev z
  exact ⟨f,w,⟨w.legal,w.deadline p.1 p.2⟩,l,e.rev,r⟩

#print axioms descend
end

def Restore (R : Table B (m+1)) (a b z : B.O) :=
  Claim R (tag B m (snd a)) z ∧ sheet z=sheet a ∧
    ∀ j y, Graph.Entry B.rel (snd b) (B.number j) y →
      packet (stamp m z (φ B.A (sheet b) j))=y

def Game.failing (a : Game T R) : Hull.Query B where
  holds s _ h := Fault T R s h
  defined := by
    intro Y Γ x y z h _ k
    exact exposed (view_Fault T (a.expose Γ) (object (available h)) (object (available k)))

def Game.witness (a : Game T R) : Hull.Query B where
  holds := Restore R
  defined := by
    intro Y Γ x y z h b k
    refine exposed ?_
    have hi : Object B (params Γ) x := object (available h)
    have hb : Object B (params Γ) y := object (available b)
    have hk : Object B (params Γ) z := object (available k)
    have u := a.expose Γ
    unfold Restore
    vector_game

structure Locked (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B) : Prop where
  rich : Rich δ
  fails : ∀ s, Low δ s → Fails T R s → ∃ h, Low δ h ∧ Fault T R s h
  restore : ∀ a b, Low δ a → Low δ b → (∃ z, Restore R a b z) →
    ∃ z, Low δ z ∧ Restore R a b z

theorem Game.lock (a : Game T R) (s : B.O) : ∃ δ, Low δ s ∧ Locked T R δ := by
  let Q : Bool→Hull.Query B := fun b => if b then a.failing else a.witness
  obtain ⟨δ,l,t,h⟩ := Hull.rich_above Q s
  exact ⟨δ,l,t,fun s v q => h true s s v v q,h false⟩

#print axioms Game.lock

namespace Locked
variable (x : Locked T R δ) (a₀ : Game T R)
  (earlier : ∀ V, V<U → Vertical R δ V) (bound : U.owner≤δ.val)

include x a₀ earlier bound

theorem falling_call (p : R U s) (q : Linked (rise δ) m s d) (c : Call R d k h)
    (l : Low δ h) : ∃ g, Linked (rise δ) m g h ∧ Call R s k g := by
  obtain ⟨g,w⟩ := low_present x.rich.toCore (a₀.fits c.2).1 l
  have b := q.rev.offer w.rev c.1
  have u := (a₀.fits p).2.1 _ b.1.cut
  have y := (Moment.owner_le u.le).trans bound
  refine ⟨g,w,b,(earlier _ u y _ _ w).mpr ?_⟩
  rw [←q.tags _ b.1.cut]
  exact c.2

theorem ascend (q : Linked (rise δ) m s d) (p : R U s) :
    R ((rise δ).shiftTime U) d := by
  have w := a₀.fits p
  refine (a₀.read _ _).mpr ⟨q.under w.1 (rise_ok.mpr bound) w.2,q.lawful w.1,?_⟩
  intro failed
  obtain ⟨h,l,u⟩ := x.fails d (q.low x.rich w.1) failed
  let X := fun d => ∃ s, Linked (rise δ) m s d ∧ Claim R U s
  have f : Internal X := by
    apply a₀.internal
    intro Y Γ u h e
    unfold X
    vector_game
  refine u.impossible f ⟨_,q,p⟩ ?_ ?_
  · rintro ⟨s,t,r⟩
    rw [Good,t.same]
    exact ((a₀.read _ _).mp r).2.good
  rintro i _ ⟨s,t,r⟩ c
  obtain ⟨g,v,z⟩ := x.falling_call a₀ earlier bound r t c (ClosedRead.ask_low x.rich.toCore l i)
  obtain ⟨f,b,y⟩ := a₀.step r z
  obtain ⟨d,e,j⟩ := t.transfer v b
  exact ⟨d,e,f,j,y⟩

omit earlier bound in
theorem vertical (U : Moment B (m+1)) : Vertical R δ U := by
  refine a₀.earlier (P:=Vertical R δ) (fun _ h p => view_Vertical p _ h) ?_ U
  intro U ih bound s d h
  exact ⟨x.ascend a₀ ih bound h,descend a₀ ih bound h⟩

omit earlier bound in
theorem smaller (q : Linked (rise δ) m s d) (v : U.owner≤δ.val)
    (a : R ((rise δ).shiftTime U) d) : R U s :=
  (x.vertical a₀ _ v _ _ q).mpr a

omit earlier bound in
theorem bigger (q : Linked (rise δ) m s d) (v : U.owner≤δ.val)
    (a : R U s) : R ((rise δ).shiftTime U) d :=
  (x.vertical a₀ _ v _ _ q).mp a

end Locked

#print axioms Locked.vertical
#print axioms Locked.ascend
end
end YNext.Inside.Language.Multi
