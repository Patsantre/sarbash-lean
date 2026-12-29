import Dogma.Parties
import Dogma.Origins



set_option autoImplicit false
namespace Dogma.Third

inductive Source where | statute | otherAct | agreement
  deriving Repr, DecidableEq

inductive Targets where | left | right | both
  deriving Repr, DecidableEq

structure Arrangement where
  key : Deal
  left : Person
  right : Person
  kind : Nat
  subject : Object
  deriving Repr, DecidableEq

def stranger (c : Arrangement) (p : Person) := p != c.left && p != c.right

structure Grant where
  basis : Source
  recipient : Person
  targets : Targets
  deriving Repr, DecidableEq

def aim (c : Arrangement) (t : Targets) (d : Person) :=
  match t with
  | .left => d == c.left
  | .right => d == c.right
  | .both => d == c.left || d == c.right

def towards (c : Arrangement) (items : List (Item Grant)) (person defendant : Person) :=
  stranger c person && items.any fun g =>
    g.deal == c.key && g.what.recipient == person && aim c g.what.targets defendant

def Designated (c : Arrangement) (p d : Person) (g : Item Grant) : Prop :=
  g.deal = c.key ∧ g.what.recipient = p ∧
    ((d = c.left ∧ (g.what.targets = .left ∨ g.what.targets = .both)) ∨
     (d = c.right ∧ (g.what.targets = .right ∨ g.what.targets = .both)))

theorem aim_iff (c : Arrangement) (d : Person) (t : Targets) :
    aim c t d = true ↔
      ((d = c.left ∧ (t = .left ∨ t = .both)) ∨
       (d = c.right ∧ (t = .right ∨ t = .both))) := by
  cases t <;> simp [aim]

theorem grant_iff (c : Arrangement) (items : List (Item Grant)) (p d : Person) :
    towards c items p d = true ↔
      p ≠ c.left ∧ p ≠ c.right ∧ ∃ g ∈ items, Designated c p d g := by
  simp [towards,stranger,Designated,List.any_eq_true,aim_iff,and_assoc]

theorem no_contract_type (c : Arrangement) (gs : List (Item Grant)) (p d newKind : Nat) :
    towards {c with kind := newKind} gs p d = towards c gs p d := rfl



def interests (c : Arrangement) (gs : List (Item Grant)) (p : Person) :=
  (towards c gs p c.left,towards c gs p c.right)

def coverage : Arrangement := ⟨7,10,20,1,.service 9⟩
def employee (s : Source) (target : Targets) : Item Grant :=
  ⟨2,7,⟨2,1⟩,⟨s,30,target⟩⟩

theorem workers :
    interests coverage [] 30 = (false,false) ∧
    interests coverage [employee .agreement .right] 30 = (false,true) ∧
    interests coverage [employee .statute .left] 30 = (true,false) ∧
    interests coverage [employee .otherAct .both] 30 = (true,true) ∧
    interests coverage [{employee .agreement .right with deal := 8}] 30 = (false,false) ∧
    interests coverage [employee .otherAct .both] 31 = (false,false) ∧
    interests coverage [employee .otherAct .both] 10 = (false,false) := by decide



structure Extension where
  deal : Deal
  debt : Key
  originalDebtor : Person
  creditor : Person
  named : Person
  amount : Nat
  deriving Repr, DecidableEq

structure Security where
  covers : Deal
  debt : Key
  debtor : Person
  agreement : Origin.Assembly
  limit : Nat
  deriving Repr, DecidableEq

def promise (e : Item Extension) : Bond :=
  let x := e.what
  ⟨e.uid,e.deal,e.uid,.agreement,x.originalDebtor,x.creditor,.doAct,.other x.named,1⟩

def wellNamed (e : Item Extension) :=
  let x := e.what
  x.originalDebtor != x.named && x.creditor != x.named && x.creditor != x.originalDebtor &&
    decide (0 < x.amount) && x.deal == e.deal

def guaranty (e : Item Extension) (g : Item Security) : Option Bond :=
  let x := e.what
  let a := g.what.agreement
  if wellNamed e && g.deal != e.deal && g.uid != e.uid && e.time.earlier g.time &&
    g.what.covers == e.deal && g.what.debt == x.debt && g.what.debtor == x.originalDebtor &&
    a.people.any (· == x.named) && a.people.any (· == x.creditor) &&
    Origin.concord a && decide (0 < g.what.limit) then
    some ⟨g.uid,g.deal,g.uid,.accessory,x.named,x.creditor,.doAct,.money 1,
      min x.amount g.what.limit⟩
  else none

def separate (e : Item Extension) (later : List (Item Security)) :=
  if Trace.ordered later then later.bind fun a => (guaranty e a).toList else []

def audit (e : Item Extension) (later : List (Item Security)) (t : Moment) :=
  if Trace.ordered later then some (separate e (later.filter fun g => g.time.through t)) else none

def Undertook (e : Item Extension) (g : Item Security) (b : Bond) : Prop :=
  wellNamed e = true ∧ g.deal ≠ e.deal ∧ g.uid ≠ e.uid ∧ e.time.earlier g.time = true ∧
    g.what.covers = e.deal ∧ g.what.debt=e.what.debt ∧ g.what.debtor=e.what.originalDebtor ∧
    e.what.named ∈ g.what.agreement.people ∧
    e.what.creditor ∈ g.what.agreement.people ∧ Origin.Agreed g.what.agreement ∧
    0 < g.what.limit ∧
    b = ⟨g.uid,g.deal,g.uid,.accessory,e.what.named,e.what.creditor,.doAct,.money 1,
      min e.what.amount g.what.limit⟩

theorem own_contract (e : Item Extension) (g : Item Security) (b : Bond) :
    guaranty e g = some b ↔ Undertook e g b := by
  simp [guaranty,Undertook,List.any_eq_true,Origin.concord_iff,eq_comm (a := b),and_assoc]

theorem security_iff (e : Item Extension) (gs : List (Item Security)) (b : Bond) :
    b ∈ separate e gs ↔ Trace.Admissible gs ∧ ∃ g ∈ gs, Undertook e g b := by
  cases h : Trace.ordered gs with
  | false => simp [separate,←Trace.ordered_iff,h]
  | true =>
    simp only [separate,← Trace.ordered_iff,h,if_true,true_and,Joint.collect,←own_contract]
    exact exists_congr fun g => and_congr_right fun _ => by
      cases guaranty e g <;> simp [Option.toList,eq_comm]

theorem audit_iff (e : Item Extension) (gs : List (Item Security)) (t : Moment) (b : Bond) :
    (∃ bs, audit e gs t=some bs ∧ b ∈ bs) ↔
    Trace.Admissible gs ∧ ∃ g ∈ gs, g.time.through t=true ∧ Undertook e g b := by
  by_cases h : Trace.Admissible gs
  · have s := Trace.ordered_subset h (fun g => g.time.through t)
    simp [audit,Trace.ordered_iff,h,security_iff,s,List.mem_filter,and_assoc]
  · simp [audit,Trace.ordered_iff,h]

theorem not_by_mention (e : Item Extension) (h : wellNamed e = true) :
    (promise e).debtor = e.what.originalDebtor ∧ (promise e).debtor ≠ e.what.named ∧
    separate e [] = [] := by
  simp only [wellNamed,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨rfl,h.1.1.1.1,rfl⟩

theorem never_party (c : Arrangement) (p d : Person) (gs : List (Item Grant))
    (h : towards c gs p d = true) :
    p ≠ c.left ∧ p ≠ c.right ∧ (d = c.left ∨ d = c.right) := by
  obtain ⟨x,y,_,_,_,_,z⟩ := (grant_iff _ _ _ _).mp h
  exact ⟨x,y,z.elim (fun u => Or.inl u.1) (fun u => Or.inr u.1)⟩

def postponement (p : Person := 30) : Item Extension := ⟨1,7,⟨1,1⟩,⟨7,15,10,20,p,80⟩⟩
def consent : Item Security := ⟨2,8,⟨2,1⟩,⟨7,15,10,⟨30,20,[],1,[⟨30,1⟩,⟨20,1⟩]⟩,60⟩⟩

theorem oppositeOrder :
    separate postponement [{consent with what := {consent.what with
      agreement := {consent.what.agreement with first := 20, second := 30}}}] =
    [⟨2,8,2,.accessory,30,20,.doAct,.money 1,60⟩] := by decide

theorem distinct_events :
    separate postponement [] = [] ∧
    (promise postponement).matches ⟨20,10,.doAct,.other 30,1⟩ = true ∧
    (promise postponement).matches ⟨20,30,.doAct,.other 30,1⟩ = false ∧
    separate postponement [consent] = [⟨2,8,2,.accessory,30,20,.doAct,.money 1,60⟩] ∧
    separate postponement [consent,consent] = [] ∧
    audit postponement [consent,consent] ⟨2,1⟩ = none ∧
    audit postponement [consent] ⟨2,0⟩ = some [] ∧
    audit postponement [consent] ⟨2,1⟩ = some [⟨2,8,2,.accessory,30,20,.doAct,.money 1,60⟩] ∧
    separate {postponement with what:={postponement.what with originalDebtor:=11}} [consent]=[] ∧
    separate {postponement with what:={postponement.what with debt:=16}} [consent]=[] ∧
    separate (postponement 40) [consent] = [] ∧
    separate postponement [{consent with what := {consent.what with covers := 9}}] = [] ∧
    separate postponement [{consent with what := {consent.what with
      agreement := {consent.what.agreement with votes := [⟨20,1⟩]}}}] = [] := by decide

end Dogma.Third
