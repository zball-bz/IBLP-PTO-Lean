import Strong.Slice

namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : Time G} {z : Item G} {F T : B.F} {r s : ℕ}
attribute [local instance] ordNum


variable {U : Rel G}

theorem prior_low {p : X → Time G} {f : X → B.F} (h : Uniform G U)
    (w : Vis G Γ p) (a : Term Γ.fam f) (r : ℕ) :
    LowRead G Γ (fun x => OmegaY.PTO.Gap.Uniform.prev (Write G r U (f x)) (p x)) := by
  intro Y Δ π e q z l u
  exact (lt_time l (w.comp _ (visible_map G e))).and ((h l u).or (row_low l u (e.fam a) r))

theorem ask_low (h : Uniform G U) (r : ℕ) : Strong.Step (Ask G r U) := by
  refine Strong.step ?_
  intro X Γ f i e x a u t b
  refine quantTime (G:=G) ?_
  intro Y Δ π m p l
  refine exOld (G:=G) ?_
  intro Z Θ ρ j z d
  let k := m.trans j
  have w := l.comp ρ (visible_map G j)
  exact (stamp_low w (k.real u) (k.real t) _).and
    ((payload_low (k.real b) d).and (body (F:=process 0)
      (g:=fun y => OmegaY.PTO.Gap.Uniform.prev (Write G r U (f (π (ρ y)))) (p (ρ y)))
      (Schedule.elementary 0) w (known_term d) (prior_low h w (k.fam a) _)))

theorem mask_eq (h : StampAt G r p I E) (u : Strong.Restricts G F I E T) :
    OmegaY.PTO.Gap.Uniform.prev (Write G r U T) p =
    OmegaY.PTO.Gap.Uniform.prev (Write G r U F) p := by
  funext q z
  apply propext
  refine and_congr_right fun l => or_congr Iff.rfl ?_
  exact exists_congr fun J => exists_congr fun L => exists_congr fun x =>
    and_congr_right fun v => and_congr Iff.rfl
      (u.read.trans (and_iff_left (v.before h l)))

theorem row_equation (s : SetTree.Build.Relative.Tall G.ar)
    (q : band G p = nth G (r+1))
    (a : ∀ I E : B.R, Weak.Clock G I E → ∃ T, Strong.Restricts G F I E T ∧
      ∀ x, Strong.Bit G F I E x ↔ Ask G r U T I E x) :
    RowAt G r F p z ↔ process 0 (base G) p z
      (OmegaY.PTO.Gap.Uniform.prev (Write G r U F) p) := by
  constructor
  · rintro ⟨I,E,x,t,m,f⟩
    obtain ⟨T,u,k⟩ := a I E t.2.valid
    obtain ⟨y,w,j,o,v⟩ := (k _).mp f
    obtain rfl := t.single j
    obtain rfl := m.single o
    rwa [mask_eq t u] at v
  intro d
  obtain ⟨I,E,b⟩ := at_all G s (placeAt G p)
  obtain ⟨y,m⟩ := payload z
  obtain ⟨T,u,k⟩ := a I E b.valid
  have t : StampAt G r p I E := ⟨q,b⟩
  exact ⟨_,_,_,t,m,(k _).mpr ⟨_,_,t,m,by rw [mask_eq t u];exact d⟩⟩

#print axioms ask_low
#print axioms row_equation

end
end GapStudy.GapNext.Rich
