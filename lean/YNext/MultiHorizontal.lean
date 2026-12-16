import YNext.MultiPrice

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


theorem Lowers.cheaper (p : Lowers δ A C) (b : Fin (m+1)) (x y : Fin 3) :
    Promote (atTop b C x) (atTop b A y) := ⟨rfl,rfl,p.less,p.before⟩

theorem Lowers.earlier (p : Lowers δ A C)
    (a : Allows δ.val U.digit) (v : U.fee<(atTop b A 0).fee) :
    U.fee<(atTop b C 0).fee := by
  rw [Moment.fee_lt] at v ⊢
  exact v.imp_right (fun z => ⟨z.1,p.preserves _ a z.2⟩)

theorem Available.allows (v : Available (rise δ).rev m s) (q : Lawful m s) (h : listed s i) :
    Allows δ.val (stamp m s i).digit := ⟨(q.valid h).1,(v _ h).2⟩

theorem lower_margin (p : Lowers δ A C) (c : ¬start B.A (sheet s) i) (a : Lawful m s)
    (e : stamp m s i=atTop b A 0) (v : Available (rise δ).rev m s) :
    Margin s i (atTop b C 0) := by
  intro j h
  have q := (a.edge _ _ h).2 c
  rw [e] at q
  refine ⟨⟨q.1,.inl ⟨rfl,p.earlier (v.allows a h.left) (q.beforeZero rfl)⟩⟩,?_⟩
  intro z
  have w := a.route.link _ h.left z
  have r := (a.link _ h.left z).child i h
  rw [e] at r
  have y := a.ray_owner w.stack
  rw [q.1] at y
  have t : (stamp m s (rho B.A (sheet s) j)).owner<δ.val :=
    (v _ (w.dest a.route).1).1.resolve_right y.ne
  exact fun x h f => p.earlier (h.mono t.le) (r.here q.1 x h f)

theorem LastPair.compress (p : LastPair s i) (a : Clear T R s) (z : Game T R)
    (e : stamp m s i=atTop b A 0) (v : Available (rise δ).rev m s)
    (y : Lowers δ A C) :
    ∃ d, Dropped m s d i ∧ Clear T R d ∧ stamp m d i=atTop b C 0 ∧
      stamp m d (tip B.A (sheet s))=atTop b C 1 := by
  obtain ⟨d,u,h,l⟩ := reshape_pair a.1 p (by rw [e];exact y.cheaper b 0 0)
    (lower_margin y p.cont a.1 e v) (next_top _ _) rfl rfl y.after
  exact ⟨d,u,u.clear a z,h,l⟩

def Return (T : Case.Table B) (R : Table B (m+1)) (s : B.O) (i j : B.N) (d : B.O) :=
  sheet d=raise B.A (sheet s) (tip B.A (sheet s)) j ∧ Clear T R d ∧
  stamp m d (tip B.A (sheet s))=stamp m s i ∧ EarlierPair m s d i



theorem LastPair.horizontal (p : LastPair s i) (a : Clear T R s) (z : Game T R)
    (e : stamp m s i=atTop b A 0) (room : Reserve A 1) : ∃ d, Return T R s i 0 d := by
  obtain ⟨δ,u,r⟩ := z.lock s
  have available := (framed_low r.rich a.1).mp u
  have h := available.allows a.1 p.adj.left
  rw [e] at h
  obtain ⟨C,q,_⟩ := room.next h
  obtain ⟨d,v,y,_,l⟩ := p.compress a z e available q
  have h : stamp m d (tip B.A (sheet d))=atTop b C 1 := by rw [v.same,l]
  obtain ⟨f,g,c,t,w⟩ := y.promote z y.1.stem.top (by rw [h];rfl)
    (U:=atTop b A 0) (by rw [h];exact q.cheaper b 1 0) rfl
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
end YNext.Inside.Language.Multi
