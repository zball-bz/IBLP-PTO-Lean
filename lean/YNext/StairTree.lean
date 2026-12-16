import YNext.Stair

/-! The sequence of first rows in the staircases forms a single
backbone. Every other point lies on one of its finite side paths. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Stair
open WF030 Tiles Tiles.Mode

theorem first_two (n : ℕ) : line (layer n) 1=⟨1,[0,1],[]⟩ ∧
    line (layer n) 2=⟨1,[0,1,2],[]⟩ := by
  have p := old (Nat.zero_le n)
  rw [lineInitial p (by decide : 1≤(layer 0).length) (by decide),
      lineInitial p (by decide : 2≤(layer 0).length) (by decide)]
  exact ⟨rfl,rfl⟩

theorem find (v : Site (layer n) i) :
    i=1 ∨ i=2 ∨ ∃ k t, k≤n ∧ t≤k ∧ i=addr k t := by
  have p := v.1
  have u := v.2
  by_cases s : i≤2
  · omega
  right;right
  have h : i<start (n+1) := by rw [←size];omega
  clear u v
  induction n with
  | zero =>
    change i<4 at h
    exact ⟨0,0,le_rfl,le_rfl,show i=3 by omega⟩
  | succ n ih =>
    by_cases lt : i<start (n+1)
    · obtain ⟨k,t,l,d,e⟩ := ih lt
      exact ⟨k,t,l.trans (Nat.le_succ _),d,e⟩
    rw [next (n+1)] at h
    exact ⟨n+1,i-start (n+1),le_rfl,by omega,by unfold addr;omega⟩

theorem first_edge (n : ℕ) : Qedge (layer n) 0 1 :=
  Qedge.lift (X:=layer 0) ⟨by decide,by decide,rfl⟩ (old (Nat.zero_le n))

theorem second_edge (n : ℕ) : Qedge (layer n) 1 2 :=
  Qedge.lift (X:=layer 0) ⟨by decide,by decide,rfl⟩ (old (Nat.zero_le n))

theorem parent (h : k≤n) (l : t≤k) :
    Qedge (layer n) (col k t) (addr k t) := by
  have u := (live h l).2
  have s := profile h l
  have q := (sound030.ofPath (path n)).rows _ (live h l).1 u
  have e := q.dstFather (by rw [s.count];omega)
  have a := s.back t (Nat.le_succ _)
  have d : (line (layer n) (addr k t)).father=col k t := by
    rw [←e,s.count,show t+2-2=t by omega,a]
  exact ⟨d ▸ q.left,u,d⟩

theorem track (h : k≤n) : Track (layer n) (col k) (k+1) :=
  ⟨fun _ p => parent h (Nat.le_of_lt_succ p)⟩

theorem axis (n : ℕ) : Track (layer n) spine (n+3) := by
  constructor
  intro i l
  match i with
  | 0 => exact first_edge _
  | 1 => exact second_edge _
  | i+2 => exact parent (by omega : i≤n) (Nat.zero_le _)

theorem below (h : k≤n) (l : t≤k) : Under (layer n) (spine (k+2)) (addr k t) :=
  (track h).between (Nat.zero_le (t+1)) (by omega)

theorem inside_step {x y z : ℕ} (v : Qedge (layer n) x z) (q : x≤y) (m : y≤z) :
    Under (layer n) x y := by
  have p : Site (layer n) z := ⟨Nat.zero_lt_of_lt v.lt,v.bound⟩
  rcases find p with rfl|rfl|⟨k,t,h,l,rfl⟩
  · have := v.lt
    rcases (show y=x ∨ y=1 by omega) with rfl|rfl
    · exact .refl
    exact .one v
  · have d := v.father.symm.trans (second_edge n).father
    rcases (show y=x ∨ y=2 by omega) with rfl|rfl
    · exact .refl
    exact .one v
  have d := v.father.symm.trans (parent h l).father
  subst x
  cases t with
  | succ t =>
    have e : addr k (t+1)=col k (t+1)+1 := by rw [addr,col];omega
    rcases (show y=col k (t+1) ∨ y=addr k (t+1) by omega) with e'|e'
    · rw [e'];exact .refl
    rw [e'];exact .one v
  | zero =>
    simp only [col] at q ⊢
    rcases m.eq_or_lt with e|e
    · rw [e];exact .one v
    cases k with
    | zero =>
      change 2≤y at q
      change y<3 at e
      rw [show y=2 by omega];exact .refl
    | succ k =>
      change start k ≤ y at q
      change y<start (k+1) at e
      rw [next] at e
      let j := y-start k
      have u : j≤k := by unfold j;omega
      have z : y=addr k j := by unfold addr j;omega
      have r := (track (k:=k) (n:=n) (by omega)).between (show 1≤j+1 by omega)
        (by omega)
      rw [z];exact r

theorem planar (n : ℕ) : Planar (layer n) := by
  intro i j k g m t
  induction g with
  | refl =>
    rw [Nat.le_antisymm t m];exact .refl
  | @step u v d e ih =>
    rcases le_total j u with h|h
    · exact ih h
    exact d.trans (inside_step e h t)

theorem isolated (h : k≤n) (l : t≤k) (p : 0<t)
    (f : Under (layer n) (addr k t) j) : j≤addr k k := by
  by_contra! d
  have prev : k<n := by
    rcases h.eq_or_lt with r|le
    · subst k
      rcases f.le.eq_or_lt with e|e
      · unfold addr at *;omega
      obtain ⟨_,_,u⟩ := f.last e
      have b := u.bound
      rw [edge] at b
      omega
    exact le
  have u : Under (layer n) (addr k t) (start (k+1)) :=
    planar n f (by rw [next];unfold addr;omega) (by rw [next];exact d)
  have e : Qedge (layer n) (start k) (start (k+1)) :=
    parent (n:=n) (k:=k+1) prev (Nat.zero_le _)
  have v := (u.pop e (by rw [next];unfold addr;omega)).le
  unfold addr at v;omega

#print axioms track
#print axioms planar
#print axioms isolated
end Stair
end YNext
