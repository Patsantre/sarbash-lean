import Dogma.Priority
import Dogma.Gain



set_option autoImplicit false
namespace Dogma.Priority

def standard : Issue → Rule
  | .time => ⟨314,0⟩
  | .parts => ⟨311,0⟩
  | .place => ⟨316,0⟩
  | .penalty => ⟨23,2⟩
  | .substitution => ⟨409,0⟩
  | .other k => ⟨k,0⟩

structure Inquiry where
  specific : Finding
  otherLaw : Finding
  clashWithNature : Bool
  needed : Bool := true
  deriving Repr, DecidableEq




def layer (q : Inquiry) : Subject → Finding
  | .corporate | .restitution | .supply | .named => combination q.specific q.otherLaw
  | _ => q.specific

def table (s : Subject) (i : Issue) (q : Inquiry) : Record := fun
  | .obligation => .resolved (standard i)
  | .sale | .contract | .transaction | .similar | .principles => .missing
  | _ => layer q s

def consideration (s : Subject) (i : Issue) (q : Inquiry) :=
  generalFor s (table s i q) q.needed q.clashWithNature

def accesses (s : Subject) (i : Issue) (q : Inquiry) :=
  consideration s i q == .consider (.reached .obligation (.resolved (standard i)))

def Subsidiary (s : Subject) (q : Inquiry) : Prop :=
  q.needed = true ∧ layer q s = .missing ∧
    (s = .supply ∨ s = .named ∨ q.clashWithNature = false)

theorem accesses_iff (s : Subject) (i : Issue) (q : Inquiry) :
    accesses s i q = true ↔ Subsidiary s q := by
  simp only [accesses,beq_iff_eq,consideration,application_iff,Subsidiary]
  cases s <;> simp [hierarchy,at_head,table,forbid,layer,and_assoc]

theorem special_free (x y : Finding) :
    combination x y = .missing ↔ x = .missing ∧ y = .missing := by
  cases x <;> cases y <;> simp [combination]
  split <;> simp

theorem corporate_iff (q : Inquiry) :
    accesses .corporate .penalty q = true ↔
      q.needed = true ∧ q.specific = .missing ∧ q.otherLaw = .missing ∧
      q.clashWithNature = false := by
  simp [accesses_iff,Subsidiary,layer,special_free,and_assoc]

theorem general_time (s : Subject) (q : Inquiry) (h : Subsidiary s q) :
    consideration s .time q = .consider (.reached .obligation (.resolved ⟨314,0⟩)) :=
  eq_of_beq ((accesses_iff s .time q).mpr h)



structure Compact where
  issuer : Person
  claimant : Person
  members : List Person
  undertakes : Bool
  sum : Nat
  penaltyClause : Bool
  deriving Repr, DecidableEq

def undertaken (e : Item Compact) : Option Bond :=
  let c := e.what
  if c.undertakes && c.members.any (· == c.issuer) && c.issuer != c.claimant &&
      decide (0 < c.sum) then
    some ⟨e.uid,e.deal,e.uid,.corporate,c.issuer,c.claimant,.doAct,.money 1,c.sum⟩
  else none

def clause (e : Item Compact) (q : Inquiry) :=
  (undertaken e).isSome && e.what.penaltyClause && accesses .corporate .penalty q

theorem clause_iff (e : Item Compact) (q : Inquiry) :
    clause e q = true ↔
      e.what.undertakes = true ∧ e.what.issuer ∈ e.what.members ∧
        e.what.issuer ≠ e.what.claimant ∧ 0 < e.what.sum ∧
        e.what.penaltyClause = true ∧ Subsidiary .corporate q := by
  simp [clause,undertaken,accesses_iff,List.any_eq_true,and_assoc]
  split <;> simp_all [and_assoc]

structure Exceptions where
  law : Bool := false
  act : Bool := false
  terms : Bool := false
  usage : Bool := false
  nature : Bool := false
  deriving Repr, DecidableEq

def noneApply (x : Exceptions) :=
  !(x.law || x.act || x.terms || x.usage || x.nature)

def NoException (x : Exceptions) : Prop :=
  x.law = false ∧ x.act = false ∧ x.terms = false ∧ x.usage = false ∧ x.nature = false

theorem clear_iff (x : Exceptions) : noneApply x = true ↔ NoException x := by
  simp [noneApply,NoException,Bool.or_eq_false_iff,and_assoc]

def partialRefusal (face amount : Nat) (x : Exceptions) :=
  decide (0 < amount) && decide (amount < face) && noneApply x

def gainRefusal (q : Inquiry) (face amount : Nat) (x : Exceptions) :=
  accesses .gain .parts q && partialRefusal face amount x

theorem refusal_iff (q : Inquiry) (face amount : Nat) (x : Exceptions) :
    gainRefusal q face amount x = true ↔ Subsidiary .gain q ∧
      0 < amount ∧ amount < face ∧ NoException x := by
  simp [gainRefusal,partialRefusal,clear_iff,accesses_iff,and_assoc]




structure Accord where
  given : Bool
  harmsOthers : Bool
  harmsPublic : Bool
  exchange : Object
  size : Nat
  deriving DecidableEq, Repr



def inKind : Object → Bool
  | .thing _ | .money _ => true
  | _ => false

theorem inKind_iff (o : Object) :
    inKind o = true ↔ (∃ i, o = .thing i) ∨ ∃ j, o = .money j := by
  cases o <;> simp [inKind]

def mayAgree (q : Inquiry) (a : Accord) :=
  accesses .restitution .substitution q && !a.harmsOthers && !a.harmsPublic

def substitute (b : Bond) (q : Inquiry) (a : Accord) (received : Option (Item Delivery)) :=
  let enough := received.any (fun e => e.uid != b.source && e.what.units == a.size &&
    ({b with object := a.exchange} : Bond).direct e)
  if b.basis == Ground.restitution && b.debtor != b.creditor && mayAgree q a &&
      a.given && inKind a.exchange && enough then 0 else b.units

def Replaced (b : Bond) (q : Inquiry) (a : Accord) (received : Option (Item Delivery)) : Prop :=
  b.basis = .restitution ∧ b.debtor ≠ b.creditor ∧ Subsidiary .restitution q ∧ a.harmsOthers = false ∧
    a.harmsPublic = false ∧ a.given = true ∧
    ((∃ i, a.exchange=.thing i) ∨ ∃ j, a.exchange=.money j) ∧
    ∃ e, received = some e ∧ e.uid ≠ b.source ∧ e.what.units = a.size ∧
      Qualifies {b with object := a.exchange} e

theorem replacement_iff (b : Bond) (q : Inquiry) (a : Accord) (got : Option (Item Delivery))
    (pos : 0 < b.units) :
    substitute b q a got = 0 ↔ Replaced b q a got := by
  cases got <;>
    simp [substitute,Replaced,mayAgree,accesses_iff,inKind_iff,Option.any,direct_iff,Nat.ne_of_gt pos,and_assoc]

theorem agreement_alone (b : Bond) (q : Inquiry) (a : Accord) :
    substitute b q a none = b.units := by simp [substitute,Option.any]

def gap : Inquiry := ⟨.missing,.missing,false,true⟩
def obligation : Item Compact := ⟨1,7,⟨1,1⟩,⟨10,20,[10,20],true,100,true⟩⟩
def agreement : Accord := ⟨true,false,false,.thing 3,1⟩
def restore : Bond := Gain.restore {Gain.right with what := {Gain.right.what with units := 100}}
def inLieu : Item Delivery := ⟨5,7,⟨5,1⟩,⟨3,10,20,.thing 3,1⟩⟩

theorem checks :
    consideration .harm .place gap = .consider (.reached .obligation (.resolved ⟨316,0⟩)) ∧
    consideration .harm .place {gap with clashWithNature := true} = .incompatibleNature ∧
    consideration .harm .place {gap with needed := false} = .unnecessary ∧
    consideration .harm .place {gap with specific := .unknown} = .consider (.reached .chapter59 .unknown) ∧
    consideration .gain .parts {gap with specific := .excluded} = .consider (.reached .chapter60 .excluded) ∧
    gainRefusal gap 100 40 {} = true ∧
    gainRefusal gap 100 40 {usage := true} = false ∧
    gainRefusal gap 100 100 {} = false ∧
    clause obligation gap = true ∧
    clause {obligation with what := {obligation.what with undertakes := false}} gap = false ∧
    clause obligation {gap with otherLaw := .excluded} = false ∧
    clause obligation {gap with clashWithNature := true} = false ∧
    substitute restore gap agreement (some inLieu) = 0 ∧
    substitute restore gap agreement none = 100 ∧
    substitute restore gap {agreement with harmsPublic := true} (some inLieu) = 100 ∧
    substitute restore gap {agreement with harmsOthers := true} (some inLieu) = 100 ∧
    substitute restore gap agreement
      (some {inLieu with what := {inLieu.what with recipient := 21}}) = 100 := by decide

end Dogma.Priority
