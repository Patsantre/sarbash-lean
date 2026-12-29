import Dogma.DebitExpiryLimit
import Dogma.SecondaryTriedTests

set_option autoImplicit false
set_option maxHeartbeats 9500000
namespace Dogma.DebitExpiry.Tests
open Secondary Secondary.Means Secondary.Means.Instant
open Secondary.Means.Instant.Presentation Secondary.Trials Test

def day7 : Moment := ⟨7,1⟩
def demand (n : Nat) := {send n with time := day7}
def first : Tried.File := Tried.Tests.witness
def yes : Choice := Tried.Tests.path false
def no : Choice := {yes with accessNow := false}

def on7 (n : Nat) (p := Evidence.unknown) (f := noOther) : Docket :=
  let s := bank n day7
  {item n f with bank := {s with order := {s.order with permit := p}}}



def transfer := paid false 43 81 ⟨6,4⟩
def part (n : Nat) (p := Evidence.unknown) :=
  {on7 n p with entries := [transfer]}

def original : Grant := ⟨701,first.before.order,none,none⟩
def live : Book := ⟨original,none⟩
def expiry : Book := ⟨{original with expires := some day7},none⟩
def recall : Book := ⟨{original with revoked := some day7},none⟩

def project (r : Tried.Reading) :=
  (r.aggregate,r.first.canDebit,r.second.booked.principalLeft,r.second.canDebit,r.second.canOffset)
def raw (a : Docket) (n : Nat) (c : Choice) (i := first) :=
  (explain {} a (demand n) i c).map project
def rows (b : Book) (a : Docket) (n : Nat) (i := first)
    (how : Means.Reading := .uncovered) :=
  (b.readings {treatment := how} a (demand n) i).map fun x =>
    (x.1.accessNow,project x.2,Triangle.reaches x.2.second (demand n))



theorem originalCase :
    emptyAttempt (on7 0 .no).facts.principal.b first.before first.instruction.time 100
      first.instruction = true ∧
    (on7 0 .no).bank.order.account = first.before.order.account ∧
    examine {} (on7 0 .no) (demand 100) = some .yes ∧
    examine {} (on7 100) (demand 1) = some .unknown ∧
    raw (on7 0 .no) 100 no = some (.yes,0,100,0,0) ∧
    rows expiry (on7 0 .no) 100 = [(false,(.yes,0,100,0,0),true)] ∧
    (∀ c, Tried.explain {} (on7 0 .no) (demand 100) first c = none) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro c
  cases e : Tried.explain {} (on7 0 .no) (demand 100) first c with
  | none => rfl
  | some r => exact False.elim (by cases ((old_iff ..).mp e).2)

theorem originalControls :
    raw (on7 0 .yes) 100 yes = some (.yes,0,100,0,0) ∧
    raw (on7 100 .yes) 1 yes = some (.no,0,100,100,0) ∧
    raw (on7 0 .yes facts) 1 (Tried.Tests.path true) = some (.no,0,100,0,100) ∧
    raw (part 0 .yes) 57 yes = some (.yes,0,57,0,0) ∧
    raw (part 0 .yes) 58 yes = some (.no,0,57,0,0) ∧
    raw (part 56 .yes) 1 yes = some (.yes,0,57,56,0) ∧
    raw (part 57 .yes) 1 yes = some (.no,0,57,57,0) ∧
    raw (part 58 .yes) 1 yes = some (.no,0,57,57,0) ∧
    raw {on7 0 .yes with history := ⟨call,some (reply 0 (some last))⟩} 1 yes =
      some (.no,0,100,0,0) ∧
    raw {on7 0 .yes with history := ⟨call,none⟩} 100 yes = some (.yes,0,100,0,0) := by
  repeat' first | apply And.intro | rfl



theorem threshold :
    rows live (part 56) 1 = [(true,(.yes,0,57,56,0),true)] ∧
    rows live (part 56) 2 = [(true,(.no,0,57,56,0),false)] ∧
    rows live (part 57) 1 = [(true,(.no,0,57,57,0),false)] ∧
    rows expiry (part 56) 1 = [(false,(.yes,0,57,0,0),true)] ∧
    rows expiry (part 57) 1 = [(false,(.yes,0,57,0,0),true)] ∧
    rows recall (part 56) 1 = [(false,(.yes,0,57,0,0),true)] ∧
    rows recall (part 57) 1 = [(false,(.yes,0,57,0,0),true)] ∧
    rows expiry (part 57) 56 = [(false,(.yes,0,57,0,0),true)] ∧
    rows expiry (part 57) 57 = [(false,(.yes,0,57,0,0),true)] ∧
    rows recall (part 57) 57 = [(false,(.yes,0,57,0,0),true)] ∧
    rows recall (part 57) 58 = [(false,(.no,0,57,0,0),false)] := by
  repeat' first | apply And.intro | rfl

theorem alternatives :
    rows live (part 56) 1 first .exhaust = [(true,(.no,0,57,56,0),false)] ∧
    rows live (part 56) 57 first .complete = [(true,(.yes,0,57,56,0),true)] ∧
    rows live (part 57) 1 first .complete = [(true,(.no,0,57,57,0),false)] ∧
    rows expiry (part 57) 57 first .exhaust = [(false,(.yes,0,57,0,0),true)] ∧
    rows expiry (part 57) 57 first .complete = [(false,(.yes,0,57,0,0),true)] ∧
    rows expiry {part 57 with relation := {basic 100 with bound := 56}} 57 =
      [(false,(.no,0,57,0,0),false)] := by
  repeat' first | apply And.intro | rfl


theorem concrete :
    ∃ r, (no,r) ∈ expiry.readings {} (part 57) (demand 57) first ∧
      r.first.booked.principalLeft = 100 ∧ r.first.canDebit = 0 ∧
      r.second.booked.cash = 43 ∧ r.second.booked.principalLeft = 57 ∧
      r.second.canDebit = 0 ∧ (expiry.answer {} (part 57) (demand 57) = some .yes ↔
      57 ≤ (part 57).relation.bound ∧ 57 ≤ r.second.booked.principalLeft) := by
  have exampleRow : (expiry.check {} (part 57) (demand 57) first no).map
      (fun r => (r.first.booked.principalLeft,r.first.canDebit,r.second.booked.cash,
        r.second.booked.principalLeft,r.second.refusedOrLate,r.second.canOffset)) =
      some (100,0,43,57,100,0) := rfl
  obtain ⟨r,checked,values⟩ := Option.map_eq_some'.mp exampleRow
  have m := (Book.membership ..).mpr checked
  simp only [Prod.mk.injEq] at values
  obtain ⟨x,y,u,z,all,off⟩ := values
  have f (w : World) (h : Fits (part 57).facts w) : w = no.path := by
    have k := (worlds_iff ..).mpr h
    change w ∈ [no.path] at k
    simpa using k
  exact ⟨r,m,x,y,u,z,Book.afterStop_iff (t := day7) m (Or.inl rfl) rfl rfl f all off⟩

def absent : Book := ⟨{original with issued := {original.issued with permit := .no}},none⟩
def other : Grant := ⟨702,(bank 0 day7).order,none,none⟩
def another : Book := {expiry with other := some other}
def uncertain : Book :=
  {expiry with other := some {other with issued := {other.issued with permit := .unknown}}}
def noPaper := {first with before := {first.before with
    order := {first.before.order with permit := .no}}}



theorem notRetroactive :
    absent.answer {} (part 57) (demand 57) = some .yes ∧
    absent.attempt {} (part 57) (demand 57) noPaper no.path = none ∧
    rows absent (part 57) 57 noPaper = [] ∧
    rows expiry (part 57) 57 noPaper = [] ∧
    rows ⟨{original with expires := some ⟨6,1⟩},none⟩ (part 57) 57 = [] ∧
    rows ⟨{original with revoked := some ⟨6,1⟩},none⟩ (part 57) 57 = [] ∧
    rows ⟨{original with revoked := some ⟨6,2⟩},none⟩ (part 57) 57 =
      [(false,(.yes,0,57,0,0),true)] ∧
    rows ⟨{original with expires := some ⟨7,2⟩},none⟩ (part 57) 1 =
      [(true,(.no,0,57,57,0),false)] ∧
    rows ⟨{original with revoked := some ⟨7,2⟩},none⟩ (part 57) 1 =
      [(true,(.no,0,57,57,0),false)] ∧
    rows ⟨other,none⟩ (part 57) 1 = [] ∧
    rows ⟨other,some original⟩ (part 57) 1 = [] := by
  repeat' first | apply And.intro | rfl

theorem otherGround :
    another.cited.right (part 57).bank.order = .no ∧
    another.additional (part 57).bank.order = .yes ∧
    rows another (part 57) 1 = [(true,(.no,0,57,57,0),false)] ∧
    rows another (part 56) 1 = [(true,(.yes,0,57,56,0),true)] ∧
    rows ⟨original,some other⟩ (part 56) 1 = [(true,(.yes,0,57,56,0),true)] ∧
    rows ⟨expiry.cited,some {other with issued := {other.issued with debt := 8}}⟩ (part 57) 57 =
      [(false,(.yes,0,57,0,0),true)] ∧
    rows ⟨expiry.cited,some {other with issued := {other.issued with account := 67}}⟩ (part 57) 57 =
      [(false,(.yes,0,57,0,0),true)] ∧
    rows expiry {part 57 with facts := facts} 1 = [(false,(.no,0,57,0,57),false)] := by
  repeat' first | apply And.intro | rfl



theorem doubts :
    rows uncertain (part 57) 1 =
      [(false,(.unknown,0,57,0,0),true),(true,(.unknown,0,57,57,0),false)] ∧
    uncertain.supports {} (part 57) (demand 1) first no = true ∧
    uncertain.supports {} (part 57) (demand 1) first yes = false ∧
    expiry.supports {} (part 57) (demand 57) first no = true ∧
    expiry.supports {} (part 57) (demand 57) first yes = false ∧
    expiry.answer {} (part 57 .yes) (demand 1) = some .conflict ∧
    rows expiry (part 57 .yes) 1 = [] ∧
    Book.answer ⟨original,some original⟩ {} (part 57) (demand 1) = some .conflict ∧
    rows live (part 57 .no) 1 = [] := by
  repeat' first | apply And.intro | rfl

def small := {first with instruction := {first.instruction with presented := 57}}

theorem presentation :
    raw (on7 0 .yes) 57 yes small = some (.yes,0,100,0,0) ∧
    raw (on7 0 .yes) 58 yes small = none ∧
    (expiry.attempt {} (on7 0) (demand 58) small no.path).isSome = true ∧
    expiry.answer {} (on7 0) (demand 58) = some .yes ∧
    rows expiry (on7 0) 58 small = [] ∧
    rows expiry (part 57) 1 {first with reason := .technical} = [] ∧
    rows expiry (part 57) 1 (Tried.Tests.altered fun x => {x with debtor := 3}) = [] ∧
    rows expiry (part 57) 1 (Tried.Tests.altered fun x => {x with account := 67}) = [] ∧
    rows expiry (part 57) 1 (Tried.Tests.altered fun x => {x with time := ⟨6,2⟩}) = [] ∧
    rows expiry (part 57) 1 (Tried.Tests.altered fun x => {x with transferred := 1}) = [] ∧
    rows expiry (part 57) 1 (Tried.Tests.altered fun x => {x with accepted := false}) = [] ∧
    rows live (part 57) 1 (Tried.Tests.witness day7) = [] ∧
    rows expiry (part 57) 1 (Tried.Tests.witness ⟨6,1⟩ 1) = [] ∧
    rows expiry (part 57) 1 {first with uid := transfer.uid} = [] ∧
    rows expiry {part 57 with entries := [transfer,transfer]} 1 = [] := by
  repeat' first | apply And.intro | rfl


theorem predecessor :
    (live.check {} (item 0 noOther) (send 100) first yes).map project =
      some (.yes,0,100,0,0) ∧
    (live.check {} (item 100 noOther) (send 1) first yes).map project =
      some (.no,0,100,100,0) ∧
    (live.check {} (moved 60) (send 40) first yes).map project =
      some (.yes,0,40,0,0) ∧
    (live.check {} (moved 60) (send 41) first yes).map project =
      some (.no,0,40,0,0) ∧
    rows recall (on7 100) 100 = [(false,(.yes,0,100,0,0),true)] ∧
    rows live (on7 100) 1 = [(true,(.no,0,100,100,0),false)] ∧
    rows recall (on7 100 .unknown {facts with otherBirth := day7}) 1 =
      [(false,(.no,0,100,0,100),false)] := by
  repeat' first | apply And.intro | rfl

def bankTime : Moment := ⟨7,2⟩
def after : Moment := ⟨7,3⟩
def separateDebit : Receipt :=
  ⟨702,82,bank 57 bankTime,
    {first.instruction with time := bankTime,presented := 57,transferred := 1}⟩
def afterBank (posted : Bool) : Docket :=
  {on7 57 with
    bank := bank 56 after
    entries := if posted then [transfer,separateDebit.entry] else [transfer]}
def lastDemand := {send 1 with time := after}
def left (posted : Bool) :=
  (another.check {} (afterBank posted) lastDemand first yes).map fun r =>
    (r.first.booked.cash,r.second.booked.cash,project r)




theorem postedOnce :
    another.otherPayment (afterBank true) lastDemand first separateDebit = true ∧
    another.otherPayment (afterBank false) lastDemand first separateDebit = false ∧
    another.otherPayment (afterBank true) lastDemand first {separateDebit with ground := 701} = false ∧
    another.otherPayment (afterBank true) lastDemand first
      {separateDebit with order := {separateDebit.order with transferred := 2}} = false ∧
    Book.otherPayment ⟨expiry.cited,some {other with revoked := some bankTime}⟩
      (afterBank true) lastDemand first separateDebit = false ∧
    emptyAttempt (afterBank true).facts.principal.b separateDebit.before bankTime 57
      separateDebit.order = false ∧
    left true = some (0,44,(.no,0,56,56,0)) ∧
    left false = some (0,43,(.yes,0,57,56,0)) := by
  repeat' first | apply And.intro | rfl




theorem substitution :
    raw (part 57 .no) 57 yes = none ∧
    raw (part 57 .no) 57 no = some (.yes,0,57,0,0) ∧
    (∀ u, Tried.explain {} (part 57 .no) (demand 57) first u = none) ∧
    (Tried.explain {} (part 57 .yes) (demand 1) first yes).map project =
      some (.no,0,57,57,0) ∧
    rows ⟨other,some original⟩ (part 57 .yes) 1 = [] ∧
    rows ⟨original,some other⟩ (part 57 .yes) 1 = [(true,(.no,0,57,57,0),false)] := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro u
  cases e : Tried.explain {} (part 57 .no) (demand 57) first u with
  | none => rfl
  | some r => exact False.elim (by cases ((old_iff ..).mp e).2)

end Dogma.DebitExpiry.Tests
