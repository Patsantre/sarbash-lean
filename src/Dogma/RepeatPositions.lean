import Dogma.PublicRepeat
set_option autoImplicit false
namespace Dogma.Repeat.Positions

def Fits : Step → Time → Prop
  | .made t _, x => t=x
  | .unknown, _ => True
  | .absent, _ => False

def Send (a b : Time) (s : Step) :=
  ∃ t, Fits s t ∧ earlier a t=true ∧ earlier t b=true

def Deliver (a b : Time) (s r : Step) :=
  ∃ t u, Fits s t ∧ Fits r u ∧ earlier a t=true ∧ earlier t u=true ∧ earlier u b=true

theorem recorded_iff (s t) : recorded s t=true ↔ Fits s t := by
  cases s <;> simp [recorded,Fits]

theorem room_iff (a b : Time) (s : Step) : room a b s=true ↔ Send a b s := by
  simp only [room,Bool.and_eq_true,recorded_iff,Send]
  constructor
  · rintro ⟨⟨h,k⟩,e⟩; exact ⟨_,h,k,e⟩
  · rintro ⟨t,h,k,e⟩
    cases s with
    | absent => exact False.elim h
    | made u _ => change u=t at h; subst u; exact ⟨⟨rfl,k⟩,e⟩
    | unknown =>
      exact ⟨⟨trivial,by simp [earlier,first]⟩,by simp [earlier,first] at *; omega⟩

theorem both_iff (a b : Time) (s r : Step) : both a b s r=true ↔ Deliver a b s r := by
  simp only [both,Bool.and_eq_true,room_iff,Send,Deliver]
  constructor
  · rintro ⟨⟨t,h,k,_⟩,u,g,z,n⟩
    refine ⟨first a s,u,?_,g,?_,z,n⟩
    · cases s <;> simp_all [Fits,first]
    · cases s <;> simp_all [Fits,first,earlier]
  · rintro ⟨t,u,h,g,i,j,k⟩
    refine ⟨⟨t,h,i,?_⟩,u,g,?_,k⟩
    · simp [earlier] at *; omega
    · cases s with
      | absent => exact False.elim h
      | made v _ => change v=t at h; subst v; exact j
      | unknown => simp [earlier,first] at *; omega

theorem permits (p w : Bool) :
    (limit p).allows w=true ↔ (w=true → p=true) := by
  cases p <;> cases w <;> decide

theorem oneSlot (a b : Time) :
    room a b .unknown=true ↔ a.day<b.day ∨ a.day=b.day ∧ a.pos+1<b.pos := by
  simp [room,first,recorded,earlier]

theorem twoSlots (a b : Time) :
    both a b .unknown .unknown=true ↔ a.day<b.day ∨ a.day=b.day ∧ a.pos+2<b.pos := by
  simp [both,oneSlot,first]
  omega

def Late (b : Time) (s r : Step) :=
  ∀ u h, r=.made u h → earlier b u=true → Send b u (beyond s)

theorem later_iff (b s r f) :
    (later b s r).allows f=true ↔ (f=false → Late b s r) := by
  cases r with
  | unknown | absent => simp [later,Late,Evidence.allows]
  | made u e =>
    cases f <;> simp only [later,Late,←room_iff]
    all_goals
      cases g : earlier b u <;> cases j : room b u (beyond s) <;>
        simp [Evidence.allows,g,j]

def CanPlace (a b : Time) (s r : Step) (w : Facts) :=
  (w.sent=true → Send a b s) ∧ (w.delivered=true → Deliver a b s r) ∧
  (w.sent=false → Late b s r)

theorem possible (a b s r d w) :
    Extends (restrict a b s r d) w ↔ Extends d w ∧ CanPlace a b s r w := by
  simp only [restrict,Extends,Evidence.meet_iff,later_iff,permits,room_iff,both_iff,CanPlace]
  simp only [and_assoc,and_left_comm,and_comm]

theorem actual (z s e) (h : extract z s=.ok e) (w) :
    Extends e.file w ↔ Extends (originalFile z s e.obligation e.second) w ∧
      CanPlace (instant e.obligation.paid) (instant e.second) s.dispatch s.delivery w := by
  simp only [extract,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact possible ..

theorem gap (d n : Nat) :
    ¬ ∃ x, earlier ⟨d,n⟩ x=true ∧ earlier x ⟨d,n+1⟩=true := by
  simp [earlier]
  intros
  omega

end Dogma.Repeat.Positions
