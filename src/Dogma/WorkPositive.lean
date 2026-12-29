import Dogma.WorkOrThing
import Dogma.AstreinteChoiceTests
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Action
open Nature
open Nature.Choice.Tests (file ruling)

theorem noneDue (s) (x : Nature.Suit) (t m w) (h : x.obligation.units=0) :
    pressure w s x t m=false := by
  rw [←Bool.not_eq_true,limited]
  simp [h]

theorem bothNeed (w s p c) (f : Choice.File) (n)
    (h : f.case.suit.obligation.units=0) :
    pressure w s f.case.suit f.case.date .money=false ∧
    Choice.test p c f n≠.eligible true := by
  refine ⟨noneDue _ _ _ _ _ h,?_⟩
  rw [Ne,Choice.yes]
  exact fun r => by have q := r.1.2.2.1;omega

theorem shared (s f n c)
    (h : Choice.allowed Nature.Trials.reading c f n=true)
    (u : target s=some f.case.suit.obligation.object)
    (v : Second true s) :
    pressure .lastResort s f.case.suit f.case.date .money=true ↔
    f.case.suit.alternative=false := by
  obtain ⟨⟨a,_,b,⟨d,e,j,k,l,q,g,_⟩,_⟩,_⟩ := (Choice.text ..).mp h
  rw [limited]
  constructor
  · exact fun m => (m.2.2.2.2.2.2.resolve_left (by decide)).2
  exact fun y => ⟨u,v,a,b,⟨d,e,j,k,l,q,g,.inr (.inl rfl)⟩,rfl,.inr ⟨rfl,y⟩⟩

def trade (n : Nat) : Choice.File :=
  let s := {Nature.Trials.claim {Cases.part with object:=.work 51,units:=n} with alternative:=false}
  {file with case:={ruling with suit:=s}}
def check (u : Nat) :=
  let f := trade u
  (pressure .lastResort (.task 51) f.case.suit f.case.date .money,
   Choice.test Nature.Trials.reading .principles f 11)

theorem amount :
    check 0=(false,.noOrder) ∧ check 1=(true,.eligible true) ∧
    check 2=(true,.eligible true) ∧
    pressure .general (.task 51) (trade 0).case.suit ruling.date .money=false := by
  repeat' first | apply And.intro | rfl

theorem empty (p : Nature.Policy) (x : Nature.Suit) (t m xs)
    (h : x.obligation.units=0) :
    Nature.accepts p x t m=false ∧ Nature.Personal.consider p x t xs m=false := by
  simp [Nature.accepts,Nature.Personal.consider,h]

def low (n : Nat) :=
  let x := (trade n).case.suit
  (Nature.accepts Nature.Trials.reading x ruling.date .money,
    Nature.Personal.consider Nature.Trials.reading x ruling.date [] .money)
theorem initial :
    low 0=(false,false) ∧ low 1=(true,true) ∧ low 9=(true,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Replacement.Action
