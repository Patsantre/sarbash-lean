import Dogma.NotifierClue



set_option autoImplicit false
namespace Dogma.NotifierClue
open Assumption Assumption.Inbox

structure Dossier where
  rule : Notifier.Rule
  deal : Pact
  votes : List Wills.Entry
  consent : Clause.Pair
  book : Inventory
  completeThrough : Moment

inductive Description where
  | named (who : Person)
  | indirect (c : Clues)

structure Notice where
  contract : Key
  debt : Key
  agreement : Key
  version : Key
  creditor : Person
  original : Person
  description : Description
  sender : Person
  recipient : Person
  sent : Moment
  delivered : Option Moment
  established : Moment



def Notice.letter (m : Notice) (p : Person) : Letter :=
  ⟨⟨m.contract,m.debt,m.agreement,m.version,m.creditor,m.original,p⟩,
    m.sender,m.recipient,m.sent,m.delivered,m.established⟩

def fromLetter (l : Letter) : Notice :=
  ⟨l.ref.contract,l.ref.debt,l.ref.agreement,l.ref.version,l.ref.creditor,l.ref.original,
    .named l.ref.incoming,l.sender,l.recipient,l.sent,l.delivered,l.established⟩

theorem roundtrip (l : Letter) : (fromLetter l).letter l.ref.incoming = l := rfl



def deliveryKnown (v : View) (m : Notice) : Bool :=
  match v with
  | .facts => true
  | .byDate seen => m.established.through seen

def identify (v : View) (b : Inventory) (m : Notice) : Option Person :=
  match m.description with
  | .named x => some x
  | .indirect c =>
    if deliveryKnown v m then m.delivered.bind (fun d => resolve v b d c) else none

def Names (v : View) (b : Inventory) (m : Notice) (p : Person) : Prop :=
  match m.description with
  | .named q => q = p
  | .indirect c =>
    (match v with
      | .facts => True
      | .byDate seen => m.established.through seen = true) ∧
    ∃ d, m.delivered = some d ∧ Identifies v b d c p

theorem identify_iff (v b m p) : identify v b m = some p ↔ Names v b m p := by
  cases e : m.description <;> cases v <;> cases k : m.delivered <;>
    simp [identify, Names, e, k, deliveryKnown, resolve_iff]
  split <;> simp_all [resolve_iff]

theorem names_fact {v b m p} (h : Names v b m p) : Names .facts b m p := by
  cases e : m.description with
  | named q => simpa only [Names,e] using h
  | indirect c =>
    simp only [Names,e] at h ⊢
    obtain ⟨_,d,x,y⟩ := h
    exact ⟨True.intro,d,x,persists (to_facts v) y⟩

inductive Band where
  | certain
  | inclusive



def takeNotice (j : Band) (v : View) (f : Dossier) (m : Notice) :=
  match identify v f.book m with
  | some p => p == f.deal.ref.incoming
  | none => match j with | .certain => false | .inclusive => true

def Admits (j : Band) (v : View) (f : Dossier) (m : Notice) : Prop :=
  match j with
  | .certain => Names v f.book m f.deal.ref.incoming
  | .inclusive => ∀ q, Names v f.book m q → q = f.deal.ref.incoming

theorem take_iff (j v f m) : takeNotice j v f m = true ↔ Admits j v f m := by
  cases j <;> cases e : identify v f.book m <;>
    simp [takeNotice, Admits, ← identify_iff, e]

theorem included {v f m} (h : Admits .certain v f m) : Admits .inclusive v f m := by
  intro q k
  exact Option.some.inj (((identify_iff ..).mpr k).symm.trans ((identify_iff ..).mpr h))

def letters (j v) (f : Dossier) (ms : List Notice) :=
  (ms.filter (takeNotice j v f)).map (fun m => m.letter f.deal.ref.incoming)

theorem letters_iff (j v f ms l) :
    l ∈ letters j v f ms ↔
    ∃ m ∈ ms, Admits j v f m ∧ m.letter f.deal.ref.incoming = l := by
  simp [letters, List.mem_map, List.mem_filter, take_iff, and_assoc]

def Relevant (f : Dossier) (s t : Moment) (m : Notice) :=
  m.contract = f.deal.ref.contract ∧ m.debt = f.deal.ref.debt ∧
  m.agreement = f.deal.ref.agreement ∧ m.version = f.deal.ref.version ∧
  m.creditor = f.deal.ref.creditor ∧ m.original = f.deal.ref.original ∧
  Notifier.From f.rule f.deal (m.letter f.deal.ref.incoming) ∧
  m.recipient = f.deal.ref.creditor ∧ s.through m.sent = true ∧ m.sent.through t = true

theorem relevant_iff (f s t m) :
    Notifier.Tells f.rule f.deal s t (m.letter f.deal.ref.incoming) ↔ Relevant f s t m := by
  have key : (m.letter f.deal.ref.incoming).ref = f.deal.ref ↔
      m.contract = f.deal.ref.contract ∧ m.debt = f.deal.ref.debt ∧
      m.agreement = f.deal.ref.agreement ∧ m.version = f.deal.ref.version ∧
      m.creditor = f.deal.ref.creditor ∧ m.original = f.deal.ref.original := by
    unfold Notice.letter
    cases f.deal.ref
    simp
  simp only [Notifier.Tells, key, Relevant, and_assoc]
  rfl

def Arrived (j : Band) (f : Dossier) (ms : List Notice) (s t d : Moment) :=
  ∃ m ∈ ms, Admits j .facts f m ∧ Relevant f s t m ∧
    m.delivered = some d ∧ m.sent.through d = true ∧ d.through t = true

def Established (j : Band) (f : Dossier) (ms : List Notice) (s t seen d : Moment) :=
  ∃ m ∈ ms, Admits j (.byDate seen) f m ∧ Relevant f s t m ∧
    m.established.through seen = true ∧ m.delivered = some d ∧
    m.sent.through d = true ∧ d.through m.established = true ∧ d.through t = true

theorem arrived_iff (j f ms s t d) :
    Notifier.Actual f.rule f.deal s t (letters j .facts f ms) d ↔ Arrived j f ms s t d := by
  constructor
  · rintro ⟨l,h,k,z⟩
    obtain ⟨m,mh,a,rfl⟩ := (letters_iff ..).mp h
    exact ⟨m,mh,a,(relevant_iff ..).mp k,z⟩
  · rintro ⟨m,mh,a,k,z⟩
    exact ⟨_,(letters_iff ..).mpr ⟨m,mh,a,rfl⟩,(relevant_iff ..).mpr k,z⟩

theorem established_iff (j f ms s t seen d) :
    Notifier.ReceivedBy f.rule f.deal s t seen (letters j (.byDate seen) f ms) d ↔
      Established j f ms s t seen d := by
  constructor
  · rintro ⟨l,h,k,z⟩
    obtain ⟨m,mh,a,rfl⟩ := (letters_iff ..).mp h
    exact ⟨m,mh,a,(relevant_iff ..).mp k,z⟩
  · rintro ⟨m,mh,a,k,z⟩
    exact ⟨_,(letters_iff ..).mpr ⟨m,mh,a,rfl⟩,(relevant_iff ..).mpr k,z⟩

end Dogma.NotifierClue
