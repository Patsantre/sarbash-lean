import Dogma.FaithTalkTests
set_option autoImplicit false
namespace Dogma.Faith.Negotiations



structure Wording where
  notice : Key
  version : Key
  ambiguous : Bool
  intention : Evidence
  deriving Repr, DecidableEq

structure ReadingAct where
  version : Key
  notice : Key
  writer : Person
  other : Person
  deriving Repr, DecidableEq

def offered (c : Participation) (u : Moment) (xs : List Act) (a : Act) (x : Wording) :=
  decide (a ∈ xs) && prior c u xs a && a.uid==x.notice &&
    a.what.byWhom==c.left && a.what.withWhom==c.right && a.what.type==.text x.version

def returned (c : Participation) (u : Moment) (xs : List Act) (a b : Act) :=
  decide (b ∈ xs) && visible c u b && (closes c u xs).all (fun j => b.time.through j.time) && signs a b

def later (c : Participation) (u : Moment) (b : Act) (x : Wording) (y : Item ReadingAct) :=
  y.deal==c.deal && y.what.notice==x.notice && y.what.version==x.version &&
    y.what.writer==c.left && y.what.other==c.right && b.time.earlier y.time &&
    y.time.through u

structure Findings where
  trap : Bool
  signature : Bool
  invoke : Bool
  against : Bool
  deriving Repr, DecidableEq

def judge (r : Reading) (c : Participation) (x : Wording) (hidden signed acted : Bool) :=
  let f := Form.mk c.left x.ambiguous hidden (signed && acted)
  Findings.mk (x.ambiguous && hidden) signed (abuse f c.left)
    (signed && againstWriter r f c.left)



def decideText (r : Reading) (c : Participation) (u : Moment) (xs : List Act)
    (a : Act) (x : Wording) (ys : List (Item ReadingAct)) :=
  if (assess c u xs true).isSome && offered c u xs a x &&
    duty c r .forming c.left c.right .regard && Trace.ordered ys then
    let signed := xs.any (returned c u xs a)
    let acted := xs.any fun b => returned c u xs a b && ys.any (later c u b x)
    some (x.intention.options.map fun h => judge r c x h signed acted)
  else none

theorem sent_iff (c u xs a x) : offered c u xs a x=true ↔
    During c u xs a ∧ a.uid=x.notice ∧ a.what.byWhom=c.left ∧
    a.what.withWhom=c.right ∧ a.what.type=.text x.version := by
  simp only [offered,←prior_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

theorem readings_iff (r c u xs a x ys f) :
    (∃ rs, decideText r c u xs a x ys=some rs ∧ f ∈ rs) ↔
    Account c u xs ∧ offered c u xs a x=true ∧
    duty c r .forming c.left c.right .regard=true ∧ Trace.Admissible ys ∧
    ∃ h, x.intention.allows h=true ∧
      judge r c x h (xs.any (returned c u xs a))
        (xs.any fun b => returned c u xs a b && ys.any (later c u b x))=f := by
  have v : (assess c u xs true).isSome=true ↔ Account c u xs := by
    rw [Option.isSome_iff_exists]
    simp [assess_iff]
  unfold decideText
  split <;> simp_all [Evidence.option_iff,Trace.ordered_iff,and_assoc,List.mem_map]

theorem trap_iff (r c x h signed acted) :
    (judge r c x h signed acted).trap=true ↔ x.ambiguous=true ∧ h=true := by
  simp [judge]

theorem after_iff (r c x h signed acted) :
    (judge r c x h signed acted).invoke=true ↔
      (judge r c x h signed acted).trap=true ∧ signed=true ∧ acted=true := by
  simp [judge,abuse,and_assoc]

theorem useOfDraft (r c u xs a x ys rs f)
    (ok : decideText r c u xs a x ys=some rs) (m : f ∈ rs) (useIt : f.invoke=true) :
    During c u xs a ∧ a.what.type=.text x.version ∧
    ∃ b ∈ xs, signs a b=true ∧ ∃ y ∈ ys, y.deal=c.deal ∧
      y.what.notice=a.uid ∧ y.what.version=x.version ∧ y.what.writer=c.left ∧
      y.what.other=c.right ∧ b.time.earlier y.time=true ∧ y.time.through u=true := by
  obtain ⟨_,p,_,_,_,_,rfl⟩ := (readings_iff ..).mp ⟨rs,ok,m⟩
  obtain ⟨d,k,_,_,t⟩ := (sent_iff ..).mp p
  have j := ((after_iff ..).mp useIt).2.2
  simp only [List.any_eq_true,Bool.and_eq_true] at j
  obtain ⟨b,mem,e,y,w,q⟩ := j
  refine ⟨d,t,b,mem,(Bool.and_eq_true .. |>.mp e).2,y,w,?_⟩
  simpa only [later,k,beq_iff_eq,Bool.and_eq_true,and_assoc] using q

namespace TextTrials
open Trial
def words : Wording := ⟨1,8,true,.yes⟩
def press : Item ReadingAct := ⟨5,7,⟨4,5⟩,⟨8,1,10,20⟩⟩
def check (xs : List Act) (ys : List (Item ReadingAct)) (x := words) (r := writer) :=
  decideText r examplePart ⟨4,6⟩ xs proposal x ys
def text8 := [proposal,signed 8,entry 3 .contract]
def quiet : Findings := ⟨true,true,false,true⟩
def used : Findings := ⟨true,true,true,true⟩
def attemptOnly : Findings := ⟨true,false,false,false⟩

theorem intentional :
    check [proposal] []=some [attemptOnly] ∧
    check text8 []=some [quiet] ∧ check text8 [press]=some [used] ∧
    check [proposal,signed 9] [press]=some [attemptOnly] ∧
    check text8 [{press with what:={press.what with writer:=20}}]=some [quiet] ∧
    check text8 [{press with what:={press.what with version:=9}}]=some [quiet] ∧
    check text8 [{press with time:=⟨4,2⟩}]=some [quiet] ∧
    check text8 [{press with deal:=8}]=some [quiet] ∧
    check text8 [press] {words with notice:=2}=none ∧
    check text8 [press] {words with intention:=.unknown}=some [⟨false,true,false,false⟩,used] ∧
    check text8 [press] {words with intention:=.conflict}=some [] ∧
    check text8 [press] {words with intention:=.no} {writer with trapRequired:=false}=
      some [⟨false,true,false,true⟩] ∧
    check text8 [press] words narrower=none := by
  repeat' first | apply And.intro | rfl
end TextTrials
end Dogma.Faith.Negotiations
