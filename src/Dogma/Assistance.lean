import Dogma.GoodFaith




set_option autoImplicit false
namespace Dogma.Faith

inductive Scene where
  | drafting (unclear concealment : Bool)
  | guarantee (independent paid profit : Bool)
  | burden (saleEnded buyerOwner mustRestore : Bool)
  | traffic (usual sudden doubt : Bool)
  | crane (professional goalKnown defectKnown : Bool)
  | boiler (leased asked need : Bool)
  deriving Repr, DecidableEq

inductive Act where
  | readInOwnFavor | call | pledge | verifyUser | warn | explainHeating
  deriving Repr, DecidableEq

structure Instruction where
  stage : Stage
  standard : Standard
  behavior : Mode
  act : Act
  deriving Repr, DecidableEq

def detail : Scene → Instruction
  | .drafting .. => ⟨.forming,.regard,.abstain,.readInOwnFavor⟩
  | .guarantee .. => ⟨.performing,.regard,.abstain,.call⟩
  | .burden .. => ⟨.windingUp,.regard,.abstain,.pledge⟩
  | .traffic .. => ⟨.performing,.regard,.doAct,.verifyUser⟩
  | .crane .. => ⟨.performing,.assist,.doAct,.warn⟩
  | .boiler .. => ⟨.performing,.inform,.doAct,.explainHeating⟩




def facts : Scene → Bool
  | .drafting ambiguous hidden => ambiguous && hidden
  | .guarantee independent settled seeksGain => independent && settled && seeksGain
  | .burden rescinded stillOwner due => rescinded && stillOwner && due
  | .traffic stable surged suspicion => stable && surged && suspicion
  | .crane trained knowsPurpose knowsObstacle => trained && knowsPurpose && knowsObstacle
  | .boiler lease request necessary => lease && request && necessary

def Fits : Scene → Prop
  | .drafting a b => a = true ∧ b = true
  | .guarantee i f p => i = true ∧ f = true ∧ p = true
  | .burden e o r => e = true ∧ o = true ∧ r = true
  | .traffic u s d => u = true ∧ s = true ∧ d = true
  | .crane p g k => p = true ∧ g = true ∧ k = true
  | .boiler l a n => l = true ∧ a = true ∧ n = true

theorem facts_iff (s : Scene) : facts s = true ↔ Fits s := by
  cases s <;> simp [facts,Fits,and_assoc]

structure Conduct where
  actor : Person
  forWhom : Person
  act : Act
  deriving Repr, DecidableEq

structure File where
  pair : Participation
  who : Person
  other : Person
  scene : Scene
  start : Moment
  endAt : Moment
  entries : List (Item Conduct)
  full : Bool
  deriving DecidableEq, Repr

def links (f : File) (e : Item Conduct) :=
  e.deal == f.pair.deal && e.what.actor == f.who && e.what.forWhom == f.other &&
    e.what.act == (detail f.scene).act && e.time.inside f.start f.endAt

def Named (f : File) : Prop :=
  ∃ e ∈ f.entries, e.deal = f.pair.deal ∧ e.what.actor = f.who ∧
    e.what.forWhom = f.other ∧ e.what.act = (detail f.scene).act ∧
    f.start.through e.time = true ∧ e.time.through f.endAt = true

theorem seen_iff (f : File) : f.entries.any (links f) = true ↔ Named f := by
  simp [Named,List.any_eq_true,links,Moment.inside,and_assoc]

inductive Decision where
  | malformed | otherCircumstances | incomplete | followsExample | deviates
  deriving Repr, DecidableEq

def valid (f : File) :=
  f.start.through f.endAt && Trace.ordered f.entries

def addressed (r : Reading) (f : File) :=
  let d := detail f.scene
  facts f.scene && duty f.pair r d.stage f.who f.other d.standard

def localResult (required found complete : Bool) : Decision :=
  if !found && !complete then .incomplete else
  if found == required then .followsExample else .deviates

def review (r : Reading) (f : File) : Decision :=
  if !(valid f) then .malformed
  else if !(addressed r f) then .otherCircumstances
  else localResult ((detail f.scene).behavior == .doAct) (f.entries.any (links f)) f.full

def Applicable (r : Reading) (f : File) : Prop :=
  let d := detail f.scene
  Fits f.scene ∧ f.pair.field ≠ .outside ∧ Counterparts f.pair f.who f.other ∧
  (d.standard = .general ∨ (f.pair.field = .obligation ∨ r.analogous = true) ∧ Covered r.stages d.stage)

theorem assigned_iff (r : Reading) (f : File) :
    addressed r f = true ↔ Applicable r f := by
  simp [addressed,Applicable,duty_iff,facts_iff]

def Reliable (f : File) : Prop :=
  f.start.through f.endAt = true ∧ Trace.Admissible f.entries

def Local (f : File) (x : Decision) : Prop :=
  let needed := (detail f.scene).behavior = .doAct
  match x with
  | .followsExample => (needed ∧ Named f) ∨ (¬needed ∧ ¬Named f ∧ f.full = true)
  | .deviates => (¬needed ∧ Named f) ∨ (needed ∧ ¬Named f ∧ f.full = true)
  | .incomplete => ¬Named f ∧ f.full = false
  | _ => False

def Justified (r : Reading) (f : File) (x : Decision) : Prop :=
  (¬Reliable f ∧ x = .malformed) ∨
  (Reliable f ∧ ¬Applicable r f ∧ x = .otherCircumstances) ∨
  (Reliable f ∧ Applicable r f ∧ Local f x)

theorem review_iff (r : Reading) (f : File) (x : Decision) :
    review r f = x ↔ Justified r f x := by
  have vr : valid f = true ↔ Reliable f := by simp [valid,Reliable,Trace.ordered_iff]
  simp only [review,Justified,← vr,← assigned_iff]
  cases h : valid f <;> cases g : addressed r f <;> simp [h,g]
  all_goals try exact eq_comm
  all_goals cases x <;> cases k : (detail f.scene).behavior <;>
      cases m : f.entries.any (links f) <;> cases c : f.full <;>
      simp [Local,k,←seen_iff,m,c,localResult]

def episode (s : Scene) (events : List (Item Conduct) := []) (full : Bool := true) : File :=
  ⟨examplePart,10,20,s,⟨1,0⟩,⟨20,0⟩,events,full⟩
def evidence (a : Act) (key := 7) (p := 10) : Item Conduct :=
  ⟨1,key,⟨3,1⟩,⟨p,20,a⟩⟩
def crane := Scene.crane true true true
def traffic := Scene.traffic true true true
def boiler := Scene.boiler true true true
def draft := Scene.drafting true true
def security := Scene.guarantee true true true
def burden := Scene.burden true true true

theorem conduct_examples :
    review writer (episode draft [evidence .readInOwnFavor]) = .deviates ∧
    review narrower (episode draft [evidence .readInOwnFavor]) = .otherCircumstances ∧
    review writer (episode security [evidence .call]) = .deviates ∧
    review writer (episode burden [evidence .pledge]) = .deviates ∧
    review writer (episode traffic [evidence .verifyUser]) = .followsExample ∧
    review writer (episode (.traffic true true false) []) = .otherCircumstances ∧
    review writer (episode crane [evidence .warn]) = .followsExample ∧
    review writer (episode crane [evidence .warn 8]) = .deviates ∧
    review writer (episode crane [evidence .warn 7 11] false) = .incomplete ∧
    review writer (episode (.crane true true false) []) = .otherCircumstances ∧
    review writer (episode boiler [evidence .explainHeating]) = .followsExample ∧
    review writer (episode (.boiler true false true) []) = .otherCircumstances ∧
    review writer (episode boiler [evidence .explainHeating 8]) = .deviates ∧
    review writer (episode boiler [evidence .explainHeating,evidence .warn]) = .malformed := by decide

theorem enough_information (r : Reading) (f : File) (v : Reliable f) (u : Applicable r f)
    (m : Named f) (p : (detail f.scene).behavior = .doAct) :
    review r f = .followsExample := by
  exact (review_iff _ _ _).mpr (.inr (.inr ⟨v,u,.inl ⟨p,m⟩⟩))



def sample : Nat → Scene
  | 0 => draft
  | 1 => security
  | 2 => burden
  | 3 => traffic
  | 4 => crane
  | _ => boiler

theorem polarity (n : Nat) :
    (detail (sample n)).behavior = .doAct ↔ 3 ≤ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n+5 => simp [sample,boiler,detail]

def oldFile (n : Nat) (done : Bool) (actor contract : Nat) :=
  let a := sample n
  episode a (if done then [evidence (detail a).act contract actor] else [])

theorem old003 (n actor contract : Nat) (done : Bool) :
    review writer (oldFile n done actor contract) = .followsExample ↔
    ((done = true ∧ actor = 10 ∧ contract = 7) ↔ 3 ≤ n) := by
  have hp := polarity n
  have k : facts (sample n) = true ∧ (detail (sample n)).standard ≠ .general := by
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n+5 => simp [sample,boiler,detail,facts]
  cases done <;> by_cases p : actor = 10 <;> by_cases c : contract = 7 <;>
    simp [review,oldFile,episode,valid,Trace.ordered,links,evidence,
      addressed,duty,general,reciprocal,examplePart,writer,applies,localResult,k.1,
      Moment.inside,Moment.through,Moment.earlier,p,c,hp] <;> rw [Bool.eq_iff_iff] <;> simp [p,c,hp]

end Dogma.Faith
