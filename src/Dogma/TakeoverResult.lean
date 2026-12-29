import Dogma.TakeoverCompound



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Compound
open Voice
open Life.Transfer (Priority)

def one (f : Voice.File) (u : From) (d : Moment) (i : Intent) :=
  f.mail.letters.any (received f.text (starts f u d) f.cut f.seen i)
def may (f : Voice.File) (u : From) (d : Moment) (i : Intent) :=
  f.mail.letters.any (openPost f.text (starts f u d) f.cut f.seen i)

def eventual (f : Voice.File) (u : From) (d : Moment) (i : Intent) (receivedLater : Bool) :=
  one f u d i || (receivedLater && may f u d i)

theorem delivered (f u d i z) :
    eventual f u d i z=true ↔
    Seen f.text (starts f u d) f.cut f.seen f.mail i ∨
    z=true ∧ pendingIntent f.text (starts f u d) f.cut f.seen f.mail i := by
  simp [eventual,one,may,openPost,List.any_eq_true,Seen,pertains,pendingIntent,possible]

def finish (f u d v w p) (i j : Bool) :=
  read v w p (classify .yes (eventual f u d .agree i) (eventual f u d .refuse j) false)
def fixed (g : Bool → Bool → Effect) :=
  let a := g false false
  if a=g true false ∧ a=g false true ∧ a=g true true then a else .openAnswer .uncertain

theorem certainEffect (g : Bool → Bool → Effect) (e : Effect)
    (different : e≠.openAnswer .uncertain) :
    fixed g=e ↔ ∀ i j,g i j=e := by
  unfold fixed
  dsimp only
  constructor
  · split
    · next h =>
      rintro rfl i j
      cases i <;> cases j <;> simp [←h.1,←h.2.1,←h.2.2]
    intro h;exact (different h.symm).elim
  intro h
  simp [h]


def consider (f : Voice.File) (u d v w p) (o : Opinion) :=
  if f.mail.complete=.yes then fixed (finish f u d v w p) else read v w p o

def decision (x : Record) (u : From) (v : Reading) (w : Word.View) (p : Priority) :=
  (hear (file x) u).map fun z => consider (file x) u z.1 v w p z.2

theorem decided (x : Record) (u v w p e) (h : x.complete=.yes) (g : e≠Effect.openAnswer .uncertain) :
    decision x u v w p=some e ↔
    ∃ d,Voice.Valid (file x) u d ∧ ∀ i j,finish (file x) u d v w p i j=e := by
  have c : (file x).mail.complete=.yes := h
  constructor
  · unfold decision
    cases r : hear (file x) u with
    | none => simp
    | some z =>
      obtain ⟨d,o⟩ := z
      intro result
      have s := Option.some.inj result
      simp [consider,c,certainEffect _ e g] at s
      exact ⟨d,((review ..).mp r).1,s⟩
  rintro ⟨d,k,j⟩
  unfold decision
  rw [(review _ _ d _).mpr ⟨k,rfl⟩]
  simp [consider,c,certainEffect _ e g,j]

theorem oneMode (x : Record) (u v w p m) (h : x.complete=.yes) :
    decision x u v w p=some (.known [m]) ↔
    ∃ d,Voice.Valid (file x) u d ∧ ∀ i j,finish (file x) u d v w p i j=.known [m] :=
  decided _ _ _ _ _ _ h (by simp)
end Dogma.Assumption.Takeover.Compound
