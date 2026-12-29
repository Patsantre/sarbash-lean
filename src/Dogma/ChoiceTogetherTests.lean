import Dogma.ChoiceTogetherDecision


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
namespace Dogma.Alternative.Abstain.Together.Tests
def due : Moment := ⟨5,9⟩
def t0 : Moment := ⟨4,0⟩
def ba : Act := ⟨.abstain,.shop 4 9,1⟩
def bb : Act := ⟨.abstain,.shop 4 10,1⟩
def terms : Case := ⟨51,702,11,23,⟨1,0⟩,due,[ba,bb],none,.agreement⟩
def policy : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,51,none,none⟩],.citation,.ordinary⟩
def d : Parts.Rules := ⟨terms,fun _ => policy,fun _ => true,.completion,.due,{}⟩
def third := {d with a:={terms with grantTo:=some ⟨.contract,.outsider 37⟩}}
def expr := {third with view:={third.view with after:=.expression}}
def say (a : Act) (m : Moment) : Event := ⟨41,702,m,⟨51,11,a,.oral 23 false⟩⟩
def opens (uid kind : Nat) (m : Moment) : Item Deed := ⟨uid,0,m,⟨11,.shop 4 kind⟩⟩
def same := say ba t0
def aligned := sample terms t0 due due [opens 80 10 t0]
def first : Subject := ⟨t0,11,ba⟩
def paid := some (Clock.Decision.decided .discharged)
def openUntil := some (Clock.Decision.decided (.claim (owes terms ba)))

theorem agreed :
    inspect aligned due d .first [same]=some .tie ∧
    decideAt d due [same] (some (aligned,.first))=none ∧
    choose aligned due d .first [same]=some first ∧
    forms aligned due d .first [same]=
      [(.regular same,.restraint .completed),(.silent t0 ba,.restraint .completed)] ∧
    decideWithForms d t0 [same] (some (aligned,.first))=openUntil ∧
    decideWithForms d due [same] (some (aligned,.first))=paid ∧
    decideWithForms d due [] (some (aligned,.first))=paid ∧
    decideWithForms d due [same] (some (aligned,.completion))=paid ∧
    choose aligned due d .first [say bb t0]=none ∧
    decideWithForms d due [say bb t0] (some (aligned,.first))=none := by
  repeat' first | apply And.intro | rfl

def broken := {aligned with deeds:=[opens 80 10 t0,opens 81 9 ⟨4,1⟩]}
def interval (last : Moment) := {aligned with spans:=[
    ⟨.register 702 51,terms.fromTime,due⟩,⟨.conduct 11 ba.object,t0,last⟩,
    ⟨.conduct 11 bb.object,t0,last⟩]}
def unseen := {aligned with spans:=[⟨.register 702 51,terms.fromTime,due⟩]}
def later : Moment := ⟨4,2⟩
def late := {aligned with deeds:=[opens 80 10 later]}

theorem differentQuestions :
    choose broken due d .first [same]=some first ∧
    decideWithForms d due [same] (some (broken,.first))=none ∧
    choose (interval t0) due d .first [same]=some first ∧
    progress terms (interval t0) due ba=.incompleteData ∧
    decideWithForms d due [same] (some (interval t0,.first))=none ∧
    choose unseen due d .first [same]=none ∧
    choose late due d .first [say ba later]=some ⟨later,11,ba⟩ ∧
    decideWithForms d due [say ba later] (some (late,.first))=none ∧
    decideWithForms d due [] (some (late,.first))=paid ∧
    decideWithForms d due [same] (some (late,.first))=paid := by
  repeat' first | apply And.intro | rfl

def start : Moment := ⟨6,0⟩
def stop : Moment := ⟨6,4⟩
def file := sample terms start stop stop [opens 80 10 start]
def words := say ba start

theorem afterMiss :
    inspect file stop expr .first [words]=some .tie ∧
    decideAt expr stop [words] (some (file,.first))=none ∧
    choose file stop expr .first [words]=some ⟨start,11,ba⟩ ∧
    decideWithForms expr stop [words] (some (file,.first))=paid ∧
    decideWithForms expr stop [words] (some (file,.completion))=paid ∧
    decideWithForms third stop [words] (some (file,.first))=paid ∧
    decideWithForms expr due [words] (some (file,.first))=
      some (.decided (.selectOne 37)) := by
  repeat' first | apply And.intro | rfl

theorem mandate : Ought d .first [same] t0 due aligned.deeds := by
  refine (ought_iff ..).mpr ⟨⟨6,?_⟩,due,first,by rfl⟩
  intro n hn
  have le : due.through ⟨n,0⟩ = true := (Moment.through_iff ..).mpr (.inl hn)
  have v : t0.through ⟨n,0⟩ = true := Moment.inclusive (by decide) le
  have lines : Parts.line d ⟨n,0⟩ [same]=[same] := by
    simp [Parts.line,Clock.timeline,Clock.row,Clock.moment,same,say,v,Clock.add]
  have b : Base aligned due d [same] := (base_iff ..).mp rfl
  have fr : Parts.Frame d ⟨n,0⟩ [same] :=
    ⟨b.1.1,b.1.2.1,b.1.2.2.1,Moment.inclusive b.1.2.2.2.1 le,
      by rw [lines]; exact .cons _ _ .nil (by simp)⟩
  have q := (sampleValid ⟨n,0⟩ d t0 due b.1.2.2.1 b.2.2.2.1 rfl rfl le
    aligned.deeds b.2.2.2.2.1).1
  exact ⟨fr,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,b.2.2.2.2.2.1,q.2.2.2.2.2.2⟩

end Dogma.Alternative.Abstain.Together.Tests
