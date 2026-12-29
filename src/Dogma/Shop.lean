import Dogma.Positions



namespace Dogma.Shop
set_option autoImplicit false

structure Terms where
  key : Key
  deal : Deal
  event : Key
  operator : Person
  incumbent : Person
  street : Nat
  kind : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def restraint (t : Terms) : Bond :=
  ⟨t.key,t.deal,t.event,.agreement,t.operator,t.incumbent,.abstain,.shop t.street t.kind,1⟩

theorem forbid_iff (t : Terms) (x : Demand) :
    (restraint t).matches x = true ↔ x.byWhom = t.incumbent ∧ x.against = t.operator ∧
    x.conduct = .abstain ∧ x.object = .shop t.street t.kind ∧ x.quantity = 1 := by
  rw [exact_request,eq_comm]
  cases x
  simp [Bond.answer,restraint]

theorem no_order_to_act (t : Terms) (k d : Person) (o : Object) (n : Nat) :
    (restraint t).matches ⟨k,d,.doAct,o,n⟩ = false := by
  simp [Bond.matches,restraint]

theorem no_delivery (t : Terms) (e : Item Delivery) :
    (restraint t).direct e = false := by simp [Bond.direct,restraint]

structure Opening where
  actor : Person
  street : Nat
  kind : Nat
  deriving Repr, DecidableEq

structure Record where
  terms : Terms
  throughDay : Nat
  complete : Bool
  openings : List (Item Opening)
  deriving Repr, DecidableEq

def valid (d : Record) :=
  d.terms.operator != d.terms.incumbent && decide (d.terms.first ≤ d.terms.last) &&
  Trace.ordered d.openings

def covers (t : Terms) (day : Nat) (e : Item Opening) :=
  e.what.actor == t.operator && e.what.street == t.street && e.what.kind == t.kind &&
    decide (t.first ≤ e.time.day) && decide (e.time.day ≤ t.last) && decide (e.time.day ≤ day)

def Infringement (d : Record) : Prop :=
  ∃ e ∈ d.openings, e.what.actor = d.terms.operator ∧ e.what.street = d.terms.street ∧
    e.what.kind = d.terms.kind ∧ d.terms.first ≤ e.time.day ∧
    e.time.day ≤ d.terms.last ∧ e.time.day ≤ d.throughDay

theorem observed_iff (d : Record) :
    d.openings.any (covers d.terms d.throughDay) = true ↔ Infringement d := by
  simp [Infringement,List.any_eq_true,covers,and_assoc]

inductive State where | violation | incompleteData | upcoming | stillRunning | completed
  deriving Repr, DecidableEq

def assessment (d : Record) : State :=
  if d.openings.any (covers d.terms d.throughDay) then .violation
  else if !d.complete then .incompleteData
  else if d.throughDay < d.terms.first then .upcoming
  else if d.throughDay < d.terms.last then .stillRunning
  else .completed

def Correct (d : Record) : State → Prop
  | .violation => Infringement d
  | .incompleteData => ¬Infringement d ∧ d.complete = false
  | .upcoming => ¬Infringement d ∧ d.complete = true ∧ d.throughDay < d.terms.first
  | .stillRunning => ¬Infringement d ∧ d.complete = true ∧ d.terms.first ≤ d.throughDay ∧ d.throughDay < d.terms.last
  | .completed => ¬Infringement d ∧ d.complete = true ∧ d.terms.first ≤ d.throughDay ∧ d.terms.last ≤ d.throughDay

theorem assessment_iff (d : Record) (s : State) :
    assessment d = s ↔ Correct d s := by
  cases s <;> simp only [assessment,Correct,← observed_iff] <;>
    cases h : d.openings.any (covers d.terms d.throughDay) <;>
    cases hc : d.complete <;> simp [h,hc] <;> repeat' first | split | simp_all | omega

inductive Result where
  | noAgreement
  | competitionObstacle
  | applies (link : Bond) (result : State)
  deriving Repr, DecidableEq

def decideCase (d : Record) (assent allowed : Bool) : Result :=
  if !assent then .noAgreement else if allowed then .applies (restraint d.terms) (assessment d)
  else .competitionObstacle

def Follows (d : Record) (assent allowed : Bool) : Result → Prop
  | .noAgreement => assent = false
  | .competitionObstacle => assent = true ∧ allowed = false
  | .applies b s => assent = true ∧ allowed = true ∧ b = restraint d.terms ∧ Correct d s

theorem decides (d : Record) (assent allowed : Bool) (r : Result) :
    decideCase d assent allowed = r ↔ Follows d assent allowed r := by
  cases r <;> cases assent <;> cases allowed <;>
    simp [decideCase,Follows,assessment_iff,eq_comm (a := restraint d.terms)]

def investigate (d : Record) (assent allowed : Evidence) : Option (List Result) :=
  if valid d then
    some (assent.options.bind fun x => allowed.options.map (decideCase d x))
  else none

def Ready (d : Record) : Prop :=
  d.terms.operator ≠ d.terms.incumbent ∧ d.terms.first ≤ d.terms.last ∧
    Trace.Admissible d.openings

theorem ready_iff (d : Record) : valid d = true ↔ Ready d := by
  simp [valid,Ready,Trace.ordered_iff,and_assoc]

theorem admitted_iff (d : Record) (a g : Evidence) (r : Result) :
    (∃ xs, investigate d a g = some xs ∧ r ∈ xs) ↔
    Ready d ∧ ∃ x y, a.allows x = true ∧ g.allows y = true ∧ Follows d x y r := by
  by_cases h : valid d = true
  · simp only [investigate,if_true,Option.some.injEq,← ready_iff,h,true_and]
    constructor
    · rintro ⟨_,rfl,m⟩
      obtain ⟨x,hx,hm⟩ := Joint.collect.mp m
      obtain ⟨y,hy,hr⟩ := List.mem_map.mp hm
      exact ⟨x,y,(Evidence.option_iff _ _).mp hx,(Evidence.option_iff _ _).mp hy,
        (decides _ _ _ _).mp hr⟩
    · rintro ⟨x,y,hx,hy,hf⟩
      exact ⟨_,rfl,Joint.collect.mpr ⟨x,(Evidence.option_iff _ _).mpr hx,
        List.mem_map.mpr ⟨y,(Evidence.option_iff _ _).mpr hy,(decides _ _ _ _).mpr hf⟩⟩⟩
  · simp [investigate,h,←ready_iff]

def terms : Terms := ⟨3,7,1,10,20,4,7,3,12⟩
def opening (day who street kind : Nat) : Item Opening := ⟨2,0,⟨day,1⟩,⟨who,street,kind⟩⟩
def test (day : Nat) (who := 10) (street := 4) (kind := 7) : Record :=
  ⟨terms,20,true,[opening day who street kind]⟩
def breach := Result.applies (restraint terms) .violation

theorem beginning :
    assessment {test 1 with throughDay := 1} = .upcoming ∧
    assessment {test 1 with throughDay := 3} = .stillRunning := by decide

theorem shop_limits :
    investigate (test 12) .yes .yes = some [breach] ∧
    investigate (test 12) .no .yes = some [.noAgreement] ∧
    investigate (test 12) .yes .no = some [.competitionObstacle] ∧
    investigate (test 12) .yes .unknown = some [.competitionObstacle,breach] ∧
    investigate (test 12) .conflict .yes = some [] ∧
    investigate {test 12 with terms := {terms with last := 2}} .yes .yes = none ∧
    assessment (test 2) = .completed ∧ assessment (test 3) = .violation ∧
    assessment (test 13) = .completed ∧ assessment (test 12 11) = .completed ∧
    assessment (test 12 10 5) = .completed ∧ assessment (test 12 10 4 8) = .completed ∧
    assessment {test 12 with throughDay := 11} = .stillRunning ∧
    assessment {test 13 with complete := false} = .incompleteData ∧
    assessment {test 12 with complete := false} = .violation := by decide



theorem old001 (day who shop : Nat) :
    assessment (test day who 4 shop) = .completed ↔
    ¬(who = 10 ∧ shop = 7 ∧ 3 ≤ day ∧ day ≤ 12) := by
  rw [assessment_iff]
  simp [Correct,Infringement,test,terms,opening]
  by_cases a : who = 10 <;> by_cases b : shop = 7 <;> simp [a,b] <;> omega

theorem missing_street :
    ¬ ∃ f : Nat → Nat → Nat → State,
      ∀ day who street kind, f day who kind = assessment (test day who street kind) := by
  rintro ⟨f,H⟩
  have h : State.violation = .completed := (H 12 10 4 7).symm.trans (H 12 10 5 7)
  cases h
end Dogma.Shop
