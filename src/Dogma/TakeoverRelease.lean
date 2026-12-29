import Dogma.TakeoverVoice


set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Voice
open Life.Transfer (AfterRefusal)

inductive From where | signature | effect deriving DecidableEq
def since (u : From) (a : Text) (d : Moment) :=
  match u with | .signature => d | .effect => begins a d

structure File where
  scope : Scope
  text : Text
  signed : List Signature
  mail : Mail
  cut : Moment
  seen : Moment

def formed (x : File) :=
  Wills.formed x.scope (pact x.text) (signatures x.text x.signed) x.cut

def starts (x : File) (u : From) (d : Moment) := since u x.text d
def judge (x : File) (u : From) (d : Moment) :=
  answer x.text (starts x u d) x.cut x.seen x.mail

def valid (x : File) (u : From) (d : Moment) :=
  x.text.clause==.release && fits x.text && (begins x.text d).through x.cut &&
    x.cut.through x.seen && x.mail.letters.all (fitsDate x.text (starts x u d) x.cut x.seen)

def hear (x : File) (u : From) :=
  (formed x).bind fun d =>
    if valid x u d then some (d,judge x u d) else none

def Valid (x : File) (u : From) (d : Moment) :=
  let a := pact x.text
  let xs := signatures x.text x.signed
  Wills.Ordinary a xs x.cut ∧ Wills.Candidate x.scope a xs x.cut d ∧
  (∀ s,Wills.Candidate x.scope a xs x.cut s → d.through s=true) ∧
  x.text.clause=.release ∧ Subject x.text ∧ (begins x.text d).through x.cut=true ∧
  x.cut.through x.seen=true ∧
  ∀ m ∈ x.mail.letters,fitsDate x.text (starts x u d) x.cut x.seen m=true

theorem eligible (x u d) : Valid x u d ↔ formed x=some d ∧ valid x u d=true := by
  simp [Valid,formed,Wills.first_iff,valid,subject,List.all_eq_true,and_assoc]

theorem review (x u d o) : hear x u=some (d,o) ↔ Valid x u d ∧ judge x u d=o := by
  rw [eligible]
  cases q : formed x with
  | none => simp [hear,q]
  | some k =>
    cases h : valid x u k <;> simp [hear,q,h] <;> first
      | rintro rfl; simp [h]
      | constructor
        · rintro ⟨rfl,e⟩; exact ⟨⟨rfl,h⟩,e⟩
        · rintro ⟨⟨rfl,_⟩,e⟩; exact ⟨rfl,e⟩

theorem binding (x u d o) (h : hear x u=some (d,o)) :
    effective x.scope x.text x.signed x.cut=some (begins x.text d) ∧
    (∀ p,p=x.text.ref.creditor ∨ p=x.text.ref.incoming →
       ∃ y∈x.signed,y.text=x.text ∧ y.time.through d=true ∧ y.who=p) ∧
    ¬ Wills.Voted (pact x.text) (signatures x.text x.signed) x.cut x.text.ref.original := by
  obtain ⟨⟨ord,c,w,_,b,g,_⟩,_⟩ := (review ..).mp h
  have m : Made x.scope x.text x.signed x.cut (begins x.text d) :=
    ⟨b,g,ord,d,c,w,rfl⟩
  refine ⟨(made ..).mpr m,?_,(partiesAt _ _ _ _ _ m).2.2.2.2.2⟩
  intro p l
  exact (matchesText ..).mp (c.2.2.2.1 p (by
    simp [pact,Obligations.DebtAssumption.Agreement.participants,l]))

inductive Reading where | veto | assent deriving DecidableEq
inductive Result where
  | released | assentMissing | retained | solidary | uncertain | conflict
  deriving DecidableEq, Repr

def outcome (v : Reading) (f : AfterRefusal) : Opinion → Result
  | .agreed => .released
  | .silent => if v=.veto then .released else .assentMissing
  | .refused => if f=.cautious then .retained else .solidary
  | .uncertain => .uncertain
  | .conflict => .conflict

def decideCase (x u v f) := (hear x u).map fun p => outcome v f p.2
theorem rule (x u v f r) : decideCase x u v f=some r ↔
    ∃ d, Valid x u d ∧ outcome v f (judge x u d)=r := by
  unfold decideCase
  constructor
  · cases h : hear x u with
    | none => simp
    | some p =>
      rcases p with ⟨d,o⟩
      obtain ⟨m,rfl⟩ := (review ..).mp h
      intro e
      exact ⟨d,m,Option.some.inj e⟩
  · rintro ⟨d,m,e⟩
    rw [(review x u d _).mpr ⟨m,rfl⟩]
    simp [e]

theorem refusal (x u v f) :
    (decideCase x u v f=some .retained ∨ decideCase x u v f=some .solidary) ↔
    ∃ d,Valid x u d ∧ Clear x.text (starts x u d) x.cut x.seen x.mail .agree ∧
      Seen x.text (starts x u d) x.cut x.seen x.mail .refuse ∧
      ¬Seen x.text (starts x u d) x.cut x.seen x.mail .agree := by
  have law (o : Opinion) :
      (outcome v f o=.retained ∨ outcome v f o=.solidary) ↔ o=.refused := by
    cases o <;> cases v <;> cases f <;> decide
  simp only [rule,judge,← (certain ..).2.1,← law,and_or_left,exists_or]

theorem difference (x u f) :
    decideCase x u .veto f≠decideCase x u .assent f ↔
    ∃ d,Valid x u d ∧ Complete x.text (starts x u d) x.cut x.seen x.mail ∧
      ¬Seen x.text (starts x u d) x.cut x.seen x.mail .agree ∧
      ¬Seen x.text (starts x u d) x.cut x.seen x.mail .refuse := by
  have e : decideCase x u .veto f≠decideCase x u .assent f ↔
      ∃ d,hear x u=some (d,.silent) := by
    unfold decideCase
    cases hear x u with
    | none => simp
    | some p => rcases p with ⟨d,o⟩; cases o <;> simp [outcome]
  simp only [e,review,judge,(certain ..).2.2]
end Dogma.Assumption.Takeover.Voice
