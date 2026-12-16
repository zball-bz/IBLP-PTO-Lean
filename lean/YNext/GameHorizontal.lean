import YNext.GamePairStep

/-! Horizontal reflection in the form used for a long row. Only a
final pair is changed. All earlier bands, even prior occurrences of
the top digit, remain exactly as they were. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}


def crown (B : Case n) (b : Fin (m+1)) (c : Fin 3) : Moment B (m+1) :=
  ⟨brim B,b,brim B,c,le_rfl⟩

def mobile (δ : Hull.Gate B) (b : Fin (m+1)) (c : Fin 3) : Moment B (m+1) :=
  ⟨brim B,b,δ.val,c,δ.property.2.le⟩

theorem crown_origin (B : Case n) (m : ℕ) : Origin (crown (m:=m) B 0 0) := ⟨rfl,rfl,rfl⟩

theorem crown_next (B : Case n) (b : Fin (m+1)) : Adj (crown B b 0) (crown B b 1) :=
  ⟨rfl,.inl ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem mobile_next (δ : Hull.Gate B) (b : Fin (m+1)) : Adj (mobile δ b 0) (mobile δ b 1) :=
  ⟨rfl,.inl ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem mobile_less (δ : Hull.Gate B) (b : Fin (m+1)) (x y : Fin 3) :
    Promote (mobile δ b x) (crown B b y) := ⟨rfl,rfl,δ.property.2⟩

theorem LastPair.space (p : LastPair s i) (a : Lawful m s)
    (e : stamp m s i=crown B b 0) (v : Available (rise δ).rev m s) :
    Margin s i (mobile δ b 0) := by
  intro j h
  have q := (a.edge _ _ h).2 p.cont
  rw [e] at q
  constructor
  · refine ⟨q.1,?_⟩
    rcases q.2 with ⟨r,x,⟨_,l⟩|⟨u,_⟩⟩|⟨r,x,_⟩
    · have t := (v _ h.left).2.resolve_right l.ne
      exact .inl ⟨r,x,.inl ⟨rfl,t⟩⟩
    · have u₀ : (0:Fin 3)=1 := u
      contradiction
    exact .inr ⟨r,x,rfl⟩
  intro z
  have w := a.route.link _ h.left z
  have l := (stamp m s (rho B.A (sheet s) j)).below.trans_lt (a.ray_owner w.stack)
  rw [q.1] at l
  have u := (v _ (w.dest a.route).1).2.resolve_right l.ne
  exact le_of_lt (show _<δ.val from u)

theorem LastPair.compress (p : LastPair s i) (a : Clear T R s) (z : Game T R)
    (e : stamp m s i=crown B b 0) (v : Available (rise δ).rev m s) :
    ∃ d, Dropped m s d i ∧ Clear T R d ∧ stamp m d i=mobile δ b 0 ∧
      stamp m d (tip B.A (sheet s))=mobile δ b 1 := by
  obtain ⟨d,u,h,l⟩ := reshape_pair a.1 p (by rw [e];exact mobile_less δ b 0 0)
    (p.space a.1 e v) (mobile_next δ b) rfl rfl
  exact ⟨d,u,u.clear a z,h,l⟩

def Return (T : Case.Table B) (R : Table B (m+1)) (s : B.O) (i j : B.N) (d : B.O) :=
  sheet d=raise B.A (sheet s) (tip B.A (sheet s)) j ∧ Clear T R d ∧
  stamp m d (tip B.A (sheet s))=stamp m s i ∧ EarlierPair m s d i

theorem LastPair.horizontal (p : LastPair s i) (a : Clear T R s) (z : Game T R)
    (e : stamp m s i=crown B b 0) : ∃ d, Return T R s i 0 d := by
  obtain ⟨δ,u,r⟩ := z.lock s
  obtain ⟨d,v,y,_,l⟩ := p.compress a z e ((framed_low r.rich a.1).mp u)
  have h : stamp m d (tip B.A (sheet d))=mobile δ b 1 := by rw [v.same,l]
  obtain ⟨f,g,c,t,w⟩ := y.promote z y.1.stem.top (by rw [h];rfl)
    (U:=crown B b 0) (by rw [h];exact mobile_less δ b 1 0) rfl
  have s₀ := (trim_correct y.1.stem y.1.stem.top 0 0 0 0).tip
  have h₀ : tip B.A (sheet f)=tip B.A (sheet s) := by rw [g,s₀,v.same]
  refine ⟨f,by rw [g,v.same],w,by rw [←h₀,t,e],?_⟩
  intro j n p₀
  have k : listed d j := by rw [listed,v.same];exact n
  have q := p₀.trans p.adj.lt
  have u' := c.prune.inside k (q.le.trans_eq h₀.symm)
  rw [c.keep j u' (q.trans_eq h₀.symm),v.keep j n p₀]

#print axioms LastPair.compress
#print axioms LastPair.horizontal
end
end YNext.Inside.Language
