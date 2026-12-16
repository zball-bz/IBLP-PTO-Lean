import YNext.Close

/-! Discharge the two purely numeric copy rules using the actual
terminal, ordinary and lower contexts in the upstream 1-Y algorithm. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}


theorem terminal_initial (C : TerminalCopy.Context) (l : j≤C.coordinates.x)
    (z : j=C.coordinates.x → t<C.level) :
    C.parent t j=(C.mountain.row t).parent j := by
  rcases l.eq_or_lt with rfl|a
  · have h := C.parent_low_parentCopy (z rfl) (Nat.le_refl _)
      C.coordinates.root_lt_last.ne' 0
    rw [C.coordinates.parentCopy_zero] at h
    rw [h]
    cases e : (C.mountain.row t).parent C.coordinates.x with
    | none => rfl
    | some y => rw [Option.map_some,C.coordinates.parentCopy_zero]
  exact C.parent_original a _

theorem terminal_advance (C : TerminalCopy.Context)
    (l : C.coordinates.y≤j) (u : j≤C.coordinates.x)
    (first : j=C.coordinates.y → C.level≤t)
    (last : j=C.coordinates.x → t<C.level) (b : ℕ) :
    C.parent t (C.coordinates.parentCopy b j) =
      ((C.mountain.row t).parent j).map (C.coordinates.parentCopy b) := by
  rcases l.eq_or_lt with a|a
  · subst j
    rw [C.coordinates.parentCopy_bad b le_rfl,C.parent_root_copy_high (first rfl)]
    cases e : (C.mountain.row t).parent C.coordinates.y with
    | none => rfl
    | some x => rw [Option.map_some,C.coordinates.parentCopy_good b ((C.mountain.row t).parent_left e)]
  rcases u.eq_or_lt with e|e
  · exact C.parent_low_parentCopy (last e) u a.ne' _
  exact C.parent_parentCopy_nonroot e a.ne' _ _

theorem mapped_lift (C : LowerCopy.Context) (co : C.InCone j) (high : C.floor≤t)
    (b : ℕ) :
    ((C.mountain.row t).parent j).map (fun p => p+b*C.coordinates.length) =
      ((C.mountain.row t).parent j).map (C.coordinates.parentCopy b) := by
  cases e : (C.mountain.row t).parent j with
  | none => rfl
  | some i =>
    rw [Option.map_some,Option.map_some,
      C.coordinates.parentCopy_bad b (C.root_le_of_inCone (C.high_parent_inCone co high e))]

variable (p)
def ground (e : p.upper=false) (q : p.top=p.slot+1) : TerminalCopy.Context :=
  ⟨p.L,p.Q,p.slot,p.lowPay e,q⟩
def ordinary : OrdinaryCopy.Context := ⟨p.U,p.Q⟩
def terminal (e : p.upper=true) (q : p.U.height p.last=p.slot+1) : TerminalCopy.Context :=
  ⟨p.U,p.Q,p.slot,p.topPay e,q⟩
def lower (e : p.upper=true) : LowerCopy.Context :=
  ⟨p.L,p.Q,(p.big_pay e).1,(p.big_pay e).2⟩

def atGround (e : p.upper=false) (q : p.top=p.slot+1) : Profile :=
  ⟨(p.ground e q).height,(p.ground e q).parent,p.ordinary.parent⟩
def atTop (e : p.upper=true) (q : p.U.height p.last=p.slot+1) : Profile :=
  ⟨(p.lower e).height,(p.lower e).parent,(p.terminal e q).parent⟩

theorem ground_rules (e : p.upper=false) (q : p.top=p.slot+1) :
    p.Rules (p.atGround e q) := by
  have nope : p.upper≠true := by rw [e];decide
  constructor
  · intro j l u b
    have h := l.lt_of_ne (fun z => nope (u z))
    rw [p.inc_off e,Nat.add_zero]
    exact (p.ground e q).height_parentCopy h _
  · intro j t l u
    exact terminal_initial (p.ground e q) l (fun z => (u z).resolve_left nope)
  · intro j t l u
    exact p.ordinary.parent_original (l.lt_of_ne (fun z => nope (u z).1)) _
  · intro j t l h a z b
    rw [p.back_eq (p.inc_off e _ _)]
    exact terminal_advance (p.ground e q) l h (fun v => (a v).2)
      (fun v => (z v).resolve_left nope) _
  intro j t _ h _ z b
  exact p.ordinary.parent_parentCopy (h.lt_of_ne (fun v => nope (z v).1)) _ _

theorem cone_iff (e : p.upper=true) (j : ℕ) :
    (p.lower e).InCone j ↔ p.cone j :=
  ⟨fun h => ⟨e,h.2⟩,fun h => ⟨p.cone_height h,h.2⟩⟩

theorem low_advance (e : p.upper=true) (l : p.src<j) (u : j≤p.last) (b t : ℕ) :
    (p.lower e).parent t (p.new b j) =
      (p.old.low (p.back b j t) j).map (p.new b) := by
  let C := p.lower e
  by_cases h : p.cone j
  · have co := (p.cone_iff e _).mpr h
    have rise : p.inc b j=b*C.rise := if_pos h
    rcases lt_or_ge t p.floor with a|a
    · rw [back,if_pos a]
      rw [p.forward l.le]
      exact C.parent_encode_low l u a b
    have z := p.back_bounds b j t
    have root : C.floor≤p.back b j t := by
      change p.floor≤_;rw [back,if_neg a.not_gt];omega
    have addr : p.new b j=C.coordinates.encode j b := p.forward l.le b
    rw [addr]
    rcases root.eq_or_lt with r|r
    · have upper := (z.2.2.1 r.symm).2
      rw [rise] at upper
      rw [←r]
      exact (C.parent_encode_reference (r:=t) l u co b a upper).trans
        (mapped_lift C co le_rfl b)
    have top := z.2.2.2 r
    rw [rise] at top
    have k := C.parent_encode_lifted l u co root b
    rw [←top] at k
    exact k.trans (mapped_lift C co root b)
  rw [p.back_eq (by rw [inc,if_neg h])]
  exact C.parent_outside_all u (mt (p.cone_iff e _).mp h) b

theorem upper_rules (e : p.upper=true) (q : p.U.height p.last=p.slot+1) :
    p.Rules (p.atTop e q) := by
  constructor
  · intro j l _ b
    change (p.lower e).height ((p.lower e).coordinates.parentCopy b j)=_
    rw [(p.lower e).height_parentCopy l b,inc]
    by_cases h : p.cone j
    · rw [if_pos h,if_pos ((p.cone_iff e _).mpr h)];rfl
    rw [if_neg h,if_neg (mt (p.cone_iff e _).mp h),Nat.add_zero]
    rfl
  · intro j t l _
    exact (p.lower e).parent_original l
  · intro j t l u
    exact terminal_initial (p.terminal e q) l (fun v => (u v).2)
  · intro j t l h a _ b
    have q := l.lt_of_ne (by intro v;have:= (a v.symm).1;rw [e] at this;contradiction)
    exact p.low_advance e q h b t
  intro j t l h a z b
  exact terminal_advance (p.terminal e q) l h (fun v => a v e) (fun v => (z v).2) b

#print axioms ground_rules
#print axioms upper_rules
end Plan
end YNext.Band
