import Dogma.Takeover
import Dogma.AssumptionInbox


set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Voice

inductive Intent where | agree | refuse deriving DecidableEq
structure Answer where
  text : Text
  intent : Intent
  who : Person
  addressee : Person
  sent : Moment
  delivered : Option Moment
  established : Moment

structure Mail where
  letters : List Answer
  complete : Evidence

def note (m : Answer) : Letter :=
  ⟨m.text.ref,m.who,m.addressee,m.sent,m.delivered,m.established⟩

def related (a : Text) (m : Answer) :=
  m.text==a && m.who==a.ref.original && m.addressee==a.ref.creditor

def fitsDate (a : Text) (s t k : Moment) (m : Answer) :=
  !(related a m) || Inbox.coherent (pact a) s t k (note m)

def pending (a : Text) (s t k : Moment) (m : Answer) :=
  related a m && s.through m.sent && m.sent.through t && !m.established.through k

def received (a : Text) (s t k : Moment) (y : Intent) (m : Answer) :=
  related a m && m.intent==y && (arrival (pact a) s t k (note m)).isSome

def Reach (a : Text) (s t k : Moment) (y : Intent) (m : Answer) :=
  m.text=a ∧ m.who=a.ref.original ∧ m.addressee=a.ref.creditor ∧
  m.intent=y ∧ s.through m.sent=true ∧ m.established.through k=true ∧
  ∃ d,m.delivered=some d ∧ m.sent.through d=true ∧
      d.through m.established=true ∧ d.through t=true

theorem pertains (a s t k y m) :
    received a s t k y m=true ↔ Reach a s t k y m := by
  have e : (arrival (pact a) s t k (note m)).isSome=true ↔
    ∃ d,arrival (pact a) s t k (note m)=some d := by
    cases arrival (pact a) s t k (note m) <;> simp
  simp only [received,related,Bool.and_eq_true,beq_iff_eq,e,letter_iff]
  constructor
  · rintro ⟨⟨⟨⟨u,v⟩,w⟩,z⟩,d,⟨_,_,_,b,c⟩,j⟩
    exact ⟨u,v,w,z,b,c,d,j⟩
  rintro ⟨u,v,w,z,b,c,d,j⟩
  exact ⟨⟨⟨⟨u,v⟩,w⟩,z⟩,d,⟨by simp [note,pact,u],.inl v,w,b,c⟩,j⟩

def pendingCase (a : Text) (s t k : Moment) (m : Answer) :=
  m.text=a ∧ m.who=a.ref.original ∧ m.addressee=a.ref.creditor ∧
  s.through m.sent=true ∧ m.sent.through t=true ∧ m.established.through k=false

theorem possible (a s t k m) : pending a s t k m=true ↔ pendingCase a s t k m := by
  simp [pending,related,pendingCase,and_assoc]

inductive Opinion where | agreed | refused | silent | uncertain | conflict
  deriving DecidableEq, Repr

def classify (full : Evidence) (yes no waiting : Bool) : Opinion :=
  if yes && no || full==.conflict then .conflict else
  if full != .yes || waiting then .uncertain else
  if no then .refused else if yes then .agreed else .silent



def openPost (a s t k) (y : Intent) (m : Answer) :=
  pending a s t k m && m.intent==y

def pendingIntent (a s t k) (b : Mail) (y : Intent) :=
  ∃ m ∈ b.letters, pendingCase a s t k m ∧ m.intent=y

def takeStock (f : Evidence) (p q u v : Bool) :=
  classify f p q ((u && !p) || (v && !q))

def answer (a : Text) (s t k : Moment) (b : Mail) :=
  takeStock b.complete (b.letters.any (received a s t k .agree))
    (b.letters.any (received a s t k .refuse))
    (b.letters.any (openPost a s t k .agree)) (b.letters.any (openPost a s t k .refuse))

def Seen (a s t k) (b : Mail) (y : Intent) :=
  ∃ m ∈ b.letters, Reach a s t k y m
def Clear (a s t k) (b : Mail) (y : Intent) :=
  b.complete=.yes ∧ ¬pendingIntent a s t k b y
def Complete (a s t k) (b : Mail) :=
  Clear a s t k b .agree ∧ Clear a s t k b .refuse

theorem allKnown (a s t k b) : Complete a s t k b ↔
    b.complete=.yes ∧ ¬∃ m ∈ b.letters, pendingCase a s t k m := by
  constructor
  · rintro ⟨⟨g,c⟩,_,d⟩
    refine ⟨g,?_⟩
    rintro ⟨m,h,w⟩
    cases v : m.intent
    · exact c ⟨m,h,w,v⟩
    · exact d ⟨m,h,w,v⟩
  rintro ⟨g,h⟩
  exact ⟨⟨g,fun ⟨m,i,r,_⟩ => h ⟨m,i,r⟩⟩,g,fun ⟨m,i,r,_⟩ => h ⟨m,i,r⟩⟩

theorem plain (f : Evidence) (p q u v : Bool) :
    (takeStock f p q u v=.agreed ↔ (f=.yes ∧ v≠true) ∧ p=true ∧ q≠true) ∧
    (takeStock f p q u v=.refused ↔ (f=.yes ∧ u≠true) ∧ q=true ∧ p≠true) ∧
    (takeStock f p q u v=.silent ↔ ((f=.yes ∧ u≠true) ∧ (f=.yes ∧ v≠true)) ∧
      p≠true ∧ q≠true) := by
  cases f <;> cases p <;> cases q <;> cases u <;> cases v <;> decide

theorem certain (a s t k b) :
    (answer a s t k b=.agreed ↔ Clear a s t k b .refuse ∧ Seen a s t k b .agree ∧ ¬Seen a s t k b .refuse) ∧
    (answer a s t k b=.refused ↔ Clear a s t k b .agree ∧ Seen a s t k b .refuse ∧ ¬Seen a s t k b .agree) ∧
    (answer a s t k b=.silent ↔ Complete a s t k b ∧ ¬Seen a s t k b .agree ∧ ¬Seen a s t k b .refuse) := by
  unfold answer Seen Complete Clear pendingIntent
  simpa only [Ne,List.any_eq_true,openPost,Bool.and_eq_true,beq_iff_eq,possible,pertains] using
    plain b.complete (b.letters.any (received a s t k .agree))
      (b.letters.any (received a s t k .refuse))
      (b.letters.any (openPost a s t k .agree)) (b.letters.any (openPost a s t k .refuse))



theorem invariant (p q u v : Bool) (o : Opinion) :
    (takeStock .yes p q u v=o ∧ o≠.uncertain) ↔
    ∀ i j : Bool,classify .yes (p || (i && u)) (q || (j && v)) false=o := by
  cases p <;> cases q <;> cases u <;> cases v <;> cases o <;> decide
end Dogma.Assumption.Takeover.Voice
