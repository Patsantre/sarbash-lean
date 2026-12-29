import Dogma.DemandTime



set_option autoImplicit false
namespace Dogma.DefaultTime
open DemandTime Timing

inductive Conduct where
  | refusal (act : Quality.Event) (admissibleTime : Bool)
  | omission (basis : Source) (necessary : Bool)
  | ignored
  deriving Repr, DecidableEq

structure Block where
  key : Key
  deal : Deal
  creditor : Person
  debtor : Person
  fromTime : Moment
  cured : Option Moment
  response : Conduct
  deriving Repr, DecidableEq

def active (claim : Bond) (t : Moment) (p : Block) :=
  p.key == claim.key && p.deal == claim.deal && p.creditor == claim.creditor &&
  p.debtor == claim.debtor && claim.creditor != claim.debtor && p.fromTime.through t && p.cured.all (t.earlier ·)

def Current (claim : Bond) (t : Moment) (p : Block) :=
  p.key = claim.key ∧ p.deal = claim.deal ∧ p.creditor = claim.creditor ∧
    p.debtor = claim.debtor ∧ claim.creditor ≠ claim.debtor ∧ p.fromTime.through t = true ∧ ∀ f, p.cured = some f → t.earlier f = true

theorem active_iff (claim : Bond) (t : Moment) (p : Block) :
    active claim t p = true ↔ Current claim t p := by
  cases h : p.cured <;> simp [active,Current,h,Option.all,and_assoc]

def breach (claim : Bond) (rules : List Standard.Rule) (p : Block) :=
  match p.response with
  | .refusal act admissible =>
    admissible && !act.received &&
      (Quality.inspect .alternative ⟨claim,p.fromTime,rules⟩ act).conforms
  | .omission _ necessary => necessary
  | .ignored => false

def Breach (claim : Bond) (rules : List Standard.Rule) (p : Block) :=
  (∃ e, p.response = .refusal e true ∧ e.received = false ∧
    Quality.Exact .alternative ⟨claim,p.fromTime,rules⟩ e) ∨
  ∃ s, p.response = .omission s true

theorem breach_iff (claim : Bond) (rules : List Standard.Rule) (p : Block) :
    breach claim rules p = true ↔ Breach claim rules p := by
  cases z : p.response <;> simp [breach,Breach,z,Quality.conformity_iff,and_assoc]

structure Case where
  claim : Bond
  places : List Standard.Rule
  cut : Moment
  paid : List (Item Delivery)
  blocked : List Block
  readyWithHelp : Bool
  noOtherWay : Bool
  deriving Repr, DecidableEq

def openDebt (c : Case) :=
  Trace.ordered c.paid && decide (volume c.claim c.cut c.paid < c.claim.units)
def Open (c : Case) := Trace.Admissible c.paid ∧
  ∃ n, Received c.claim c.cut c.paid n ∧ n < c.claim.units

theorem open_iff (c : Case) : openDebt c = true ↔ Open c := by
  simp [openDebt,Open,Trace.ordered_iff,← received_iff]



def remaining (c : Case) (m : Moment) :=
  {c.claim with units:=c.claim.units-volume c.claim m c.paid}

def subject (c : Case) (p : Block) :=
  match p.response with
  | .refusal e _ => remaining c e.act.time
  | _ => c.claim

def independent (c : Case) (p : Block) :=
  match p.response with
  | .refusal e _ => c.paid.all fun x => x.uid != e.act.uid && x.time != e.act.time
  | .omission s _ => c.noOtherWay && s != DemandTime.Source.act
  | .ignored => false

def identified (c : Case) (p : Block) : Prop :=
  match p.response with
  | .refusal e _ => ∀ x ∈ c.paid, x.uid ≠ e.act.uid ∧ x.time ≠ e.act.time
  | .omission s _ => c.noOtherWay=true ∧ s≠.act
  | .ignored => False

def violation (c : Case) (p : Block) :=
  independent c p && breach (subject c p) c.places p

def Violation (c : Case) (p : Block) :=
  identified c p ∧ Breach (subject c p) c.places p

theorem violation_iff (c : Case) (p : Block) : violation c p=true ↔ Violation c p := by
  cases h : p.response <;> simp [violation,Violation,independent,identified,h,List.all_eq_true,breach_iff]

def creditorLate (c : Case) :=
  openDebt c && c.readyWithHelp &&
    c.blocked.any fun p => active c.claim c.cut p && violation c p

def Mora (c : Case) :=
  Open c ∧ c.readyWithHelp = true ∧
    ∃ p ∈ c.blocked, Current c.claim c.cut p ∧ Violation c p

theorem creditor_iff (c : Case) : creditorLate c = true ↔ Mora c := by
  simp [creditorLate,Mora,List.any_eq_true,open_iff,active_iff,violation_iff,and_assoc]

inductive Protection where | isolated541 | with405
  deriving DecidableEq, Repr

def debtorLate (s : Protection) (v : Clock) (t : Terms) (c : Case) (xs : List (Item Call)) :=
  openDebt c && (deadlines c.claim v t c.cut xs).any (fun d => decide (d < c.cut.day)) &&
    !(s == .with405 && creditorLate c && c.noOtherWay)

theorem debtor_iff (s : Protection) (v : Clock) (t : Terms) (c : Case) (xs : List (Item Call)) :
    debtorLate s v t c xs = true ↔
    Open c ∧ (∃ m, Begun c.claim v t c.cut xs m ∧ m.day + grace t < c.cut.day) ∧
    ¬(s = .with405 ∧ Mora c ∧ c.noOtherWay = true) := by
  have h : (deadlines c.claim v t c.cut xs).any (fun d => decide (d < c.cut.day)) = true ↔
      ∃ m, Begun c.claim v t c.cut xs m ∧ m.day + grace t < c.cut.day := by
    simp only [List.any_eq_true,deadlines_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨d,⟨m,a,rfl⟩,g⟩
      exact ⟨m,a,g⟩
    · rintro ⟨m,a,g⟩
      exact ⟨_,⟨m,a,rfl⟩,g⟩
  simp only [debtorLate,← open_iff,← creditor_iff,← h,Bool.and_eq_true,and_assoc]
  cases s <;> cases creditorLate c <;> cases c.noOtherWay <;> simp



def ask (v : Clock) (c : Case) (t : Terms) (limit : Moment) (xs : List (Item Call)) (y : Item Call) :=
  let reversed := {c.claim with debtor:=c.claim.creditor,creditor:=c.claim.debtor}
  directed reversed y && y.time.through c.cut &&
  insist .still c.claim v t y.time limit xs && openDebt c

theorem ask_iff (v : Clock) (c : Case) (t : Terms) (limit : Moment) (xs : List (Item Call)) (y : Item Call) :
    ask v c t limit xs y = true ↔
    Directed {c.claim with debtor:=c.claim.creditor,creditor:=c.claim.debtor} y ∧
    y.time.through c.cut = true ∧
    insist .still c.claim v t y.time limit xs = true ∧ Open c := by
  simp [ask,directed_iff,open_iff,and_assoc]

def afterRequest (v : Clock) (strict : Bool) (c : Case) (y : Item Call) (t : Terms) (limit : Moment)
    (xs : List (Item Call)) :=
  ask v c t limit xs y && y.what.received.any (fun r =>
    c.blocked.any fun a =>
      r.through a.fromTime && active c.claim c.cut a &&
      (!strict || (c.readyWithHelp && violation c a)))

theorem post_iff (v : Clock) (strict : Bool) (c : Case) (y : Item Call) (t : Terms) (limit : Moment)
    (xs : List (Item Call)) :
    afterRequest v strict c y t limit xs = true ↔
      ask v c t limit xs y = true ∧ ∃ r, y.what.received = some r ∧
        ∃ a ∈ c.blocked, r.through a.fromTime = true ∧ Current c.claim c.cut a ∧
          (strict = false ∨ (c.readyWithHelp = true ∧ Violation c a)) := by
  cases h : y.what.received <;>
    simp [afterRequest,h,Option.any,List.any_eq_true,active_iff,violation_iff,and_assoc]

theorem caused (v : Clock) (c : Case) (y : Item Call) (t : Terms) (limit : Moment) (xs : List (Item Call))
    (h : afterRequest v true c y t limit xs = true) : creditorLate c = true := by
  obtain ⟨q,_,_,a,m,_,s,k⟩ := (post_iff _ _ _ _ _ _ _).mp h
  have o := ((ask_iff _ _ _ _ _ _).mp q).2.2.2
  rcases k with k|⟨r,p⟩
  · cases k
  · exact (creditor_iff c).mpr ⟨o,r,a,m,s,p⟩

def notice : Item Call := ⟨5,2,⟨5,1⟩,⟨7,10,20,some ⟨5,2⟩⟩⟩
def missing : Block := ⟨7,2,20,10,⟨5,3⟩,none,.omission .terms true⟩
def base : Case := ⟨b,[⟨.term,1⟩],⟨9,5⟩,[],[],true,true⟩
def noOrder := {base with blocked:=[missing]}
def unable := {noOrder with readyWithHelp:=false}
def offered : Quality.Event := ⟨⟨10,2,⟨5,2⟩,⟨7,10,20,.money 1,100⟩⟩,1,false⟩

theorem boundaries :
    debtorLate .with405 .presentation blank base pair = true ∧
    debtorLate .with405 .receipt blank base pair = false ∧
    debtorLate .with405 .receipt blank {base with cut:=⟨10,9⟩} pair = false ∧
    debtorLate .with405 .receipt blank {base with cut:=⟨11,1⟩} pair = true ∧
    debtorLate .isolated541 .presentation blank noOrder pair = true ∧
    debtorLate .with405 .presentation blank noOrder pair = false ∧
    debtorLate .with405 .presentation blank {noOrder with noOtherWay:=false} pair = true ∧
    debtorLate .with405 .presentation blank
      {base with blocked:=[{missing with cured:=some ⟨9,5⟩}]} pair = true ∧
    debtorLate .with405 .presentation blank {base with paid:=[offered.act]} pair = false ∧
    creditorLate {base with blocked:=[{missing with response:=.refusal offered true}]} = true ∧
    creditorLate {base with blocked:=[{missing with response:=.refusal {offered with place:=2} true}]} = false ∧
    creditorLate unable = false ∧ ask .presentation unable blank ⟨4,9⟩ [] notice = true ∧
    afterRequest .presentation false unable notice blank ⟨4,9⟩ [] = true ∧
    afterRequest .presentation true unable notice blank ⟨4,9⟩ [] = false ∧
    afterRequest .presentation true noOrder notice blank ⟨4,9⟩ [] = true := by decide

end Dogma.DefaultTime
