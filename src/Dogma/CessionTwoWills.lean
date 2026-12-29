import Dogma.TitleSale
import Dogma.Knowledge



set_option autoImplicit false
namespace Dogma.Cession.Holder.Document
structure Draft where
  m : Move
  rev : Key
  right : Right
  exchange : Exchange
  deriving DecidableEq
inductive Actor where | assignor | assignee
  deriving DecidableEq
structure Proof where
  about : Draft
  speaks : Actor
  person : Person
  toParty : Person
  empowered : Bool
  made : Moment
  seen : Moment
  stance : Evidence

def agent (m : Move) : Actor → Person
  | .assignor => m.old | .assignee => m.next
def addressee (m : Move) : Actor → Person
  | .assignor => m.next | .assignee => m.old

def names (x : Draft) (a : Actor) (t : Moment) (e : Proof) :=
  e.about==x && e.speaks==a && e.person==agent x.m a && e.toParty==addressee x.m a &&
  e.empowered && e.made.through x.m.date && e.made.through e.seen && e.seen.through t

def Points (x : Draft) (a : Actor) (t : Moment) (e : Proof) :=
  e.about=x ∧ e.speaks=a ∧ e.person=agent x.m a ∧ e.toParty=addressee x.m a ∧
  e.empowered=true ∧ e.made.through x.m.date=true ∧ e.made.through e.seen=true ∧
  e.seen.through t=true

theorem names_iff (x a t e) : names x a t e=true ↔ Points x a t e := by
  simp [names,Points,and_assoc]

def verdict (x : Draft) (a : Actor) (t : Moment) : List Proof → Evidence
  | [] => .unknown
  | e :: es => if names x a t e then e.stance.meet (verdict x a t es)
    else verdict x a t es

def Allows (x a t) (es : List Proof) (k : Bool) :=
  ∀ e ∈ es, Points x a t e → e.stance.allows k=true
theorem admissible (x a t es k) :
    (verdict x a t es).allows k=true ↔ Allows x a t es k := by
  unfold Allows
  induction es with
  | nil => simp [verdict,Evidence.allows]
  | cons e es ih =>
    cases g : names x a t e <;> simp [verdict,g,← names_iff,Evidence.meet_iff] at *
    all_goals first | exact ih | exact fun _ => ih

def complete (x a t es) := Allows x a t es true ∧ ¬Allows x a t es false
theorem confirmed (x a t es) : verdict x a t es=.yes ↔ complete x a t es := by
  rw [complete,← admissible,← admissible]
  cases verdict x a t es <;> decide

def pair : Evidence → Evidence → Evidence
  | .conflict,_ | _,.conflict => .conflict
  | .no,_ | _,.no => .no
  | .yes,.yes => .yes
  | _,_ => .unknown

theorem compatible (a b k) : (pair a b).allows k=true ↔
    ∃ u v, a.allows u=true ∧ b.allows v=true ∧ (u && v)=k := by
  have ex (p : Bool → Prop) : (∃ b, p b) ↔ p true ∨ p false := by
    constructor
    · rintro ⟨b,h⟩; cases b
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h|h)
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
  simp only [ex]; cases a <;> cases b <;> cases k <;> decide

def both (x t es) := pair (verdict x .assignor t es) (verdict x .assignee t es)

theorem answers (x t es k) : (both x t es).allows k=true ↔
    ∃ u v, Allows x .assignor t es u ∧ Allows x .assignee t es v ∧ (u && v)=k := by
  simp only [both,compatible,admissible]

theorem exactPair (x t es) : both x t es=.yes ↔
    complete x .assignor t es ∧ complete x .assignee t es := by
  rw [←confirmed,←confirmed,both]
  cases verdict x .assignor t es <;> cases verdict x .assignee t es <;> decide

def choice (x : Draft) : Bargain := ⟨x.m.old,x.m.next,true,true,x.right.b.units⟩
def transfer (xs : List Bond) (x : Draft) (t : Moment) (es : List Proof) (f : Votes.Facts) :=
  if both x t es=.yes then review xs x.right x.m (choice x) t f x.exchange else none

theorem proved (xs x t es f z ys) : transfer xs x t es f=some (z,ys) ↔
    complete x .assignor t es ∧ complete x .assignee t es ∧
    Votes.title x.right x.m t (choice x) f .prevent=.shifted z ∧
    x.exchange.title.basis=.agreement ∧ x.exchange.price.basis=.agreement ∧
    describes x.right x.m x.exchange=true ∧
    portfolio xs x.right.b .creditor x.m.next=some ys := by
  have guard (g : Prop) [Decidable g] (v : Option (Share × List Bond)) :
      (if g then v else none)=some (z,ys) ↔ g ∧ v=some (z,ys) := by
    by_cases h : g <;> simp [h]
  simp [transfer,guard,exactPair,certified,choice,and_assoc]

theorem cannotImpose {r m c h t p z}
    (ok : change r ⟨m,.agreement c,h⟩ t p=some z) :
    c.fromParty=m.old ∧ c.toParty=m.next ∧ c.willGive=true ∧ c.willTake=true :=
  ((change_iff ..).mp ok).2.2.2.2.2.1
end Dogma.Cession.Holder.Document
