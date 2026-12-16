import YNext.MultiHorizontal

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
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

/-! The last red point, used without its blue successor. A single
terminal edit can be carried through every trial because a supplier
at its own pivot mentions only earlier labels. -/
structure Single (s : B.O) : Prop where
  pos : 0<tip B.A (sheet s)
  cont : ¬start B.A (sheet s) (tip B.A (sheet s))
  idle : ¬hot B.A (sheet s) (tip B.A (sheet s))
  red : slot B.A (sheet s) (tip B.A (sheet s))=0

structure Solo (m : ℕ) (s d : B.O) : Prop where
  single : Single s
  lawful : Lawful m d
  same : sheet d=sheet s
  keep : EarlierPair m s d (tip B.A (sheet s))
  lower : Promote (stamp m d (tip B.A (sheet s))) (stamp m s (tip B.A (sheet s)))

omit [Dimension B] in
theorem view_Single (q : Object B Γ u) :
    Def B.H Γ (fun z => Single (u z)) := by
  have p : Def B.H Γ (fun z => 0<tip B.A (sheet (u z)) ∧
      ¬start B.A (sheet (u z)) (tip B.A (sheet (u z))) ∧
      ¬hot B.A (sheet (u z)) (tip B.A (sheet (u z))) ∧
      slot B.A (sheet (u z)) (tip B.A (sheet (u z)))=0) := by vector_form
  exact p.congr fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,
    fun f => ⟨f.pos,f.cont,f.idle,f.red⟩⟩

theorem view_Solo (q : Object B Γ u) (p : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun z => Solo m (u z) (v z)) := by
  have t : Def B.H Γ (fun z => Single (u z) ∧ Lawful m (v z) ∧
      sheet (v z)=sheet (u z) ∧ EarlierPair m (u z) (v z) (tip B.A (sheet (u z))) ∧
      Promote (stamp m (v z) (tip B.A (sheet (u z))))
        (stamp m (u z) (tip B.A (sheet (u z))))) := by vector_form
  exact t.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun f => ⟨f.single,f.lawful,f.same,f.keep,f.lower⟩⟩

namespace Single
variable (q : Single s)
include q

theorem earlier (a : Lawful m s) (v : listed s i) (h : hot B.A (sheet s) i) :
    i<tip B.A (sheet s) :=
  lt_of_le_of_ne (a.stem.max _ v) (fun e => q.idle (e ▸ h))

omit [Dimension B] in
theorem same (w : sheet d=sheet s) : Single d := by
  exact ⟨by rw [w];exact q.pos,by rw [w];exact q.cont,by rw [w];exact q.idle,
    by rw [w];exact q.red⟩

theorem ends (t : Use m s k g f) : tip B.A (sheet f)=φ B.A k (tip B.A (sheet s)) := by
  rw [t.reply.track.tip,width_cold q.idle,add_zero]

theorem image (t : Use m s k g f) : Single f := by
  have p := t.reply
  have e := p.track.icon p.src.1.stem.top
  exact ⟨by rw [q.ends t];exact p.gate.positive p.last,
    by rw [q.ends t];exact mt e.start.mp q.cont,mt p.tipHot.mp q.idle,
    by rw [q.ends t];exact e.slot.trans q.red⟩

end Single

theorem Solo.margin (b : Solo m s d) (a : Lawful m s) :
    Margin s (tip B.A (sheet s)) (stamp m d (tip B.A (sheet s))) := by
  intro j e
  have u := b.keep _ e.left e.lt
  have q : edge B.A (sheet d) j (tip B.A (sheet s)) := by rw [b.same];exact e
  have h : ¬start B.A (sheet d) (tip B.A (sheet s)) := by rw [b.same];exact b.single.cont
  refine ⟨u ▸ (b.lawful.edge _ _ q).2 h,?_⟩
  intro z
  have f := (a.route.link _ e.left z).dest a.route
  have w := (b.lawful.link _ q.left (by rw [b.same];exact z)).child _ q
  rw [b.same,u,b.keep _ f.1 (f.2.2.2.2.trans e.lt)] at w
  exact w.here (u ▸ ((b.lawful.edge _ _ q).2 h).1)

#print axioms Single.image
#print axioms Solo.margin
end
end YNext.Inside.Language.Multi
