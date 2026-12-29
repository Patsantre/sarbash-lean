import Dogma.DebtPriority




set_option autoImplicit false
namespace Dogma.Destination

inductive Signal where
  | absent | only (m : Message) | unknown | contradictory
  deriving Repr, DecidableEq

structure Departures where
  second : ExceptionFacts
  third : ExceptionFacts
  deriving Repr, DecidableEq

def usual : Departures := ⟨plain,plain⟩

inductive Selection where
  | target (why : Cause) (group : List Entry)
  | stop (why : Problem)
  deriving Repr, DecidableEq

def stage (x : ExceptionFacts) (k : Selection) :=
  match barrier x with
  | none => k
  | some z => Selection.stop z

theorem stage_iff (x : ExceptionFacts) (k : Selection) (a : Cause) (es : List Entry) :
    stage x k = .target a es ↔
      x.statute = .no ∧ x.contract = .no ∧ k = .target a es := by
  rw [← and_assoc,← barrier_iff]
  unfold stage
  cases barrier x <;> simp

def singleton : Clock → Cause
  | .terms => .maturity
  | .births => .creation
  | .mixed => .alignedCalendar

def tie : Clock → Cause
  | .terms => .equalTerms
  | .births => .equalBirth
  | .mixed => .equalCalendar



def shareClock (r : Rule) (es : List Entry) :=
  if r.subgroupClock then clock (earliest es) else clock es


def byDate (r : Rule) (p : Payment) (n : Nat) (es : List Entry) : Selection :=
  let c := clock es
  let w := earliest es
  if c == .mixed && !r.calendar then .stop .differentClocks
  else if w.isEmpty then .stop .badGroup
  else if w.length == 1 then .target (singleton c) w
  else if w.length != n && !r.subgroup then .stop .partialTie
  else if shareClock r es == .births && !r.birthTie then .stop .equalWithoutTerm
  else if shareClock r es == .terms && !r.futureTie && !samePast p w then .stop .datesNotDue
  else .target (tie (shareClock r es)) w

def DateResult (r : Rule) (p : Payment) (n : Nat) (es : List Entry)
    (a : Cause) (ys : List Entry) :=
  ys = earliest es ∧ (clock es = .mixed → r.calendar = true) ∧ ys ≠ [] ∧
    ((ys.length = 1 ∧ a = singleton (clock es)) ∨
      (ys.length ≠ 1 ∧ (ys.length ≠ n → r.subgroup = true) ∧
        (shareClock r es = .births → r.birthTie = true) ∧
        (shareClock r es = .terms → r.futureTie = true ∨ samePast p ys = true) ∧
        a = tie (shareClock r es)))

theorem byDate_iff (r : Rule) (p : Payment) (n : Nat) (es : List Entry)
    (a : Cause) (ys : List Entry) :
    byDate r p n es = .target a ys ↔ DateResult r p n es a ys := by
  have b1 {α : Type} [DecidableEq α] (t u : α) (b : Bool) :
      ¬ (t == u && !b) = true ↔ (t = u → b = true) := by
    cases b <;> simp
  have b2 (t u : Nat) (b : Bool) :
      ¬ (t != u && !b) = true ↔ (t ≠ u → b = true) := by
    cases b <;> simp
  have b3 (t u : Clock) (b c : Bool) :
      ¬ (t == u && !b && !c) = true ↔ (t = u → b = true ∨ c = true) := by
    cases b <;> cases c <;> simp
  have empty (xs : List Entry) : ¬xs.isEmpty = true ↔ xs ≠ [] := by cases xs <;> simp [List.isEmpty]
  unfold byDate DateResult
  dsimp only
  constructor
  · intro h
    repeat' first | split at h | cases h
    all_goals simp only [b1,b2,b3,empty,beq_iff_eq] at *
    all_goals simp_all
  · rintro ⟨rfl,g,e,h⟩
    rw [if_neg ((b1 _ _ _).mpr g),if_neg ((empty _).mpr e)]
    rcases h with ⟨l,rfl⟩|⟨l,u,v,w,rfl⟩
    · simp [l]
    · rw [if_neg (fun y => l ((beq_iff_eq _ _).mp y)),if_neg ((b2 _ _ _).mpr u),
        if_neg ((b1 _ _ _).mpr v),if_neg ((b3 _ _ _ _).mpr w)]

def fallback (r : Rule) (p : Payment) (es : List Entry) (d : Departures) :=
  let f := front es
  match r.path with
  | .timeOnly => stage d.third (byDate r p es.length es)
  | .securityOnly => stage d.second
      (if !es.any (·.secured) then .stop .noSecurityPriority
       else if es.all (·.secured) then .stop .allSecured
       else if f.length == 1 then .target .unsecured f
       else .stop .partialTie)
  | .context => stage d.second
      (if f.length == 1 then .target .unsecured f
       else stage d.third (byDate r p es.length f))

theorem context_iff (r : Rule) (p : Payment) (es : List Entry) (d : Departures)
    (a : Cause) (ys : List Entry) (h : r.path = .context) :
    fallback r p es d = .target a ys ↔
      d.second.statute = .no ∧ d.second.contract = .no ∧
      (((front es).length = 1 ∧ a = .unsecured ∧ ys = front es) ∨
       ((front es).length ≠ 1 ∧ d.third.statute = .no ∧ d.third.contract = .no ∧
         DateResult r p es.length (front es) a ys)) := by
  simp only [fallback,h,stage_iff]
  by_cases u : (front es).length = 1
  · simp [u,eq_comm]
  · simp [u,stage_iff,byDate_iff]

def directGroup (es : List Entry) (i : Key) :=
  es.filter (fun a => a.bond.key == i)

theorem named_iff (es : List Entry) (i : Key) (a : Entry) :
    a ∈ directGroup es i ↔ a ∈ es ∧ a.bond.key = i := by
  simp [directGroup,List.mem_filter]

def nominate (es : List Entry) (m : Message) (answer : Evidence) (rest : Selection) : Selection :=
  match answer with
  | .yes => .target .appointed (directGroup es m.forKey)
  | .no => rest
  | .unknown => .stop .missingDirection
  | .conflict => .stop .contradiction

def assignment (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  let rest := fallback r p es d
  match s with
  | .absent => rest
  | .unknown => Selection.stop .missingDirection
  | .contradictory => .stop .contradiction
  | .only m => nominate es m (implied r.view p es m) rest

def supported : Signal → Bool
  | .contradictory => false
  | .only m => !(completions m).isEmpty
  | _ => true

def Reception : Signal → Prop
  | .contradictory => False
  | .only m => ∃ k, Possible m k
  | _ => True

def possibleTerms (a : ExceptionFacts) :=
  a.statute != Evidence.conflict && a.contract != Evidence.conflict

def Terms (a : ExceptionFacts) :=
  ∃ i j, a.statute.allows i=true ∧ a.contract.allows j=true

def consistent (s : Signal) (d : Departures) :=
  supported s && possibleTerms d.second && possibleTerms d.third

def Histories (s : Signal) (d : Departures) :=
  Reception s ∧ Terms d.second ∧ Terms d.third

theorem supported_iff (s) : supported s=true ↔ Reception s := by
  cases s with
  | only m =>
    simp only [supported,Reception,← completions_iff]
    cases completions m with
    | nil => simp [List.isEmpty]
    | cons k ks => exact ⟨fun _ => ⟨k,.head _⟩,fun _ => rfl⟩
  | _ => simp [supported,Reception]

theorem possibleTerms_iff (a) : possibleTerms a=true ↔ Terms a := by
  have h (e : Evidence) : (e != Evidence.conflict)=true ↔ ∃ b, e.allows b=true := by
    cases e <;> decide
  rw [possibleTerms,Terms,Bool.and_eq_true,h,h]
  exact ⟨fun ⟨⟨i,x⟩,j,y⟩ => ⟨i,j,x,y⟩,fun ⟨i,j,x,y⟩ => ⟨⟨i,x⟩,j,y⟩⟩

theorem consistent_iff (s d) : consistent s d=true ↔ Histories s d := by
  simp only [consistent,Histories,Bool.and_eq_true,possibleTerms_iff,supported_iff,and_assoc]

def priority (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  if enoughToAsk p es then
    if r.isolatedTie && samePast p es then stage d.third (.target .isolatedTie es)
    else assignment r p es s d
  else .stop .accounts

theorem residual (r : Rule) (p : Payment) (es : List Entry)
    (d : Departures) (ys : List Entry) : fallback r p es d ≠ .target .appointed ys := by
  have t (f : List Entry) : byDate r p es.length f ≠ .target .appointed ys := by
    intro g
    obtain ⟨_,_,_,h⟩ := (byDate_iff _ _ _ _ _ _).mp g
    rcases h with ⟨_,h⟩|⟨_,_,_,_,h⟩ <;> cases u : clock f <;> cases v : shareClock r f <;> simp [u,v,singleton,tie] at h
  unfold fallback
  cases r.path <;> simp only [ne_eq,stage_iff,t]
  · split <;> simp [stage_iff,t]
  · repeat' first | split | simp
  · simp

def select (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  if consistent s d then priority r p es s d else .stop .contradiction

theorem validChoice (r p es s d a ys) :
    select r p es s d=.target a ys ↔ Histories s d ∧ priority r p es s d=.target a ys := by
  rw [select,← consistent_iff]
  cases consistent s d <;> simp

theorem appoint_iff (r : Rule) (p : Payment) (es : List Entry) (m : Message)
    (d : Departures) (ys : List Entry) (hi : r.isolatedTie = false)
    :
    select r p es (.only m) d = .target .appointed ys ↔
      Histories (.only m) d ∧ Pool p es ∧ 0 < p.units ∧ p.units < principal es ∧
      (∃ k, Possible m k) ∧ (∀ k, Possible m k → Manifest r.view p es m k) ∧
      ys = directGroup es m.forKey := by
  have h : priority r p es (.only m) d = .target .appointed ys ↔
      enoughToAsk p es = true ∧ implied r.view p es m = .yes ∧
        ys = directGroup es m.forKey := by
    simp only [priority,hi,assignment,nominate]
    cases enoughToAsk p es <;> cases implied r.view p es m <;> simp [residual,eq_comm]
  rw [validChoice,h,applies_iff,binding_iff]
  simp only [and_assoc]

end Dogma.Destination
