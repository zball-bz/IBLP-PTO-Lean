import Station.Walk

namespace GapStudy.Station.Walk
variable {m i j k n s t u v w x y z r a b c : ℕ} {f g h : Fn} {B : Book}

def Reach (m : ℕ) (B : Book) (s v j w : ℕ) (g : Fn) :=
  ∀ x, x<j → Walk m B s v x w (g x) g

theorem attach (p : Loose m B s v i v j f) (a : Increasing j k g)
    (d : Reach m B s v j w g) (t : Walk m B s w (g i) w k (jump (g i) k)) :
    Walk m B s v i w k (g ∘ f) := by
  have h := p.progress rfl
  apply ((d i h).outerH t).replace
  intro x b
  rw [Function.comp_apply,Function.comp_apply]
  rcases b.eq_or_lt with rfl|l
  · rw [p.inc.last,a.last,jump_at (a.early h).le]
  rw [p.small rfl l,jump_old _ (a.lt l h.le)]

theorem step_up (a : Walk m B s v j w k g) (t : v<w) (d : Reach m B s v j w g)
    (p : Direct m B s u i v j f) :
    Walk m B s u i w k (g ∘ f) ∧ (u=v → Walk m B s w (g i) w k (jump (g i) k)) := by
  rcases p.wire.levels.eq_or_lt with rfl|l
  · have r := a.shift p t
    exact ⟨attach p.wire.loose a.loose.inc d r,fun _ => r⟩
  exact ⟨a.read p (.inr l),fun e => (l.ne e).elim⟩

theorem outerV (p : Walk m B s u i v j f) (a : Walk m B s v j w k g)
    (t : v<w) (d : Reach m B s v j w g) :
    Walk m B s u i w k (g ∘ f) ∧ (u=v → Walk m B s w (g i) w k (jump (g i) k)) := by
  induction p with
  | row e => exact step_up a t d e
  | @read u i v j z r f h p e q ih =>
    have hh := (ih a t d).1
    have u0 := e.wire.levels
    have v0 := p.loose.levels
    rcases u0.eq_or_lt with rfl|l
    · have c := q.resolve_right (Nat.lt_irrefl _)
      subst z
      have r := hh.shift e t
      rw [Function.comp_apply,p.loose.small rfl (e.wire.progress rfl)] at r
      exact ⟨attach (e.wire.loose.comp p.loose) a.loose.inc d r,fun _ => r⟩
    exact ⟨hh.read e (.inr l),fun eq => ((l.trans_le v0).ne eq).elim⟩
  | @shift l i v j z f h p e q ih =>
    have u := (ih a t d).1
    have r := u.shift e (q.trans t)
    have b := Wire.across B v (e.wire.horiz rfl).2.1 (p.loose.inc.early (e.wire.progress rfl))
    exact ⟨attach b.loose a.loose.inc d r,fun _ => r⟩
  | replace _ e ih =>
    obtain ⟨p,r⟩ := ih a t d
    exact ⟨p.replace (fun _ l => congrArg g (e _ l)),r⟩

#print axioms outerV
end GapStudy.Station.Walk
