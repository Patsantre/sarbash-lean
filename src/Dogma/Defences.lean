import Dogma.DemandCases
import Dogma.ForeignTender
import Dogma.ReactionCases



set_option autoImplicit false
namespace Dogma.Plural.Defence

inductive Point where
  | early (due : Moment)
  | conditional (occurred : Bool)
  | void (established : Bool)
  | timeBar (expired interrupted : Bool)
  | deceit (victim : Person) (established : Bool)
  | clause (binding : Bool)
  | goods (exchange : Exchange.Case)
  deriving Repr, DecidableEq

def merchandise : Object → Bool
  | .thing _ => true
  | _ => false

theorem merchandise_iff (o : Object) : merchandise o=true ↔ ∃ n, o=.thing n := by
  cases o <;> simp [merchandise]



def oneSale (f : File) (a : Exchange.Case) :=
  f.basis == .agreement && a.p.first.basis == .agreement &&
    a.p.first.source == f.source && 0 < a.p.first.units

theorem sameSale (f a) : oneSale f a = true ↔
    f.basis = .agreement ∧ a.p.first.basis = .agreement ∧
    a.p.first.source = f.source ∧ 0 < a.p.first.units := by simp [oneSale,and_assoc]

def valid (f : File) (p k : Person) (t : Moment) : Point → Bool
  | .early d => t.earlier d
  | .conditional b => !b
  | .void b | .clause b => b
  | .timeBar l i => l && !i
  | .deceit x b => x == p && b
  | .goods a =>
    oneSale f a && a.p.first.conduct == Mode.doAct && merchandise a.p.first.object &&
    Foreign.money f.object && a.p.second == f.route p k && Exchange.available a p .suspend t false

inductive Scope where
  | shared | parties (ps : List Person)
  deriving Repr, DecidableEq

structure Reason where
  debt : Key
  deal : Deal
  against : Person
  belongs : Scope
  point : Point
  deriving Repr, DecidableEq

def participant (p : Person) : Scope → Bool
  | .shared => true
  | .parties ps => decide (p ∈ ps)





def commonGoods (f : File) (k : Person) (t : Moment) (a : Exchange.Case) :=
  let receiver := a.p.second.debtor
  decide (receiver ∈ f.group.payers.ids) && valid f receiver k t (.goods a) &&
    f.group.payers.ids.all (fun d => volume (f.route d k) t a.xs == 0)

def ground (f : File) (t : Moment) (p : Person) (r : Reason) :=
  match r.belongs,r.point with
  | .shared,.goods a => commonGoods f r.against t a
  | _,_ => valid f p r.against t r.point

def owns (f : File) (t : Moment) (p : Person) (r : Reason) :=
  wellFormed f && f.key == r.debt && f.deal == r.deal &&
    external f p r.against && participant p r.belongs && ground f t p r

def Own (f : File) (t : Moment) (p : Person) (r : Reason) :=
  Frame f ∧ f.key = r.debt ∧ f.deal = r.deal ∧ p ∈ f.group.payers.ids ∧
    r.against ∈ f.group.holders.ids ∧
    (r.belongs = .shared ∨ ∃ ps, r.belongs = .parties ps ∧ p ∈ ps) ∧
    ground f t p r = true

theorem owns_iff (f : File) (t : Moment) (p : Person) (r : Reason) :
    owns f t p r = true ↔ Own f t p r := by
  cases e : r.belongs <;> simp [owns,Own,frame_iff,endpoints,e,participant,and_assoc]

theorem excluded (f : File) (t : Moment) (p : Person) (r : Reason) (xs : List Person)
    (s : r.belongs = .parties xs) (out : p ∉ xs) : owns f t p r = false := by
  simp [owns,s,participant,out]

theorem joint (f : File) (t : Moment) (p q : Person) (r : Reason)
    (h : owns f t p r = true) (s : r.belongs = .shared) (other : q ∈ f.group.payers.ids)
    (grounds : ground f t q r = true) : owns f t q r = true := by
  obtain ⟨a,b,c,_,d,_⟩ := (owns_iff ..).mp h
  exact (owns_iff ..).mpr ⟨a,b,c,other,d,Or.inl s,grounds⟩

theorem supply (f : File) (t : Moment) (p k : Person) (a : Exchange.Case) :
    valid f p k t (.goods a) = true ↔ oneSale f a = true ∧ a.p.first.conduct = .doAct ∧
      (∃ n, a.p.first.object = .thing n) ∧ (∃ n, f.object = .money n) ∧ a.p.second = f.route p k ∧
      Exchange.Available a p .suspend t false := by
  simp [valid,Exchange.available_iff,merchandise_iff,Foreign.money_iff,and_assoc]

theorem commonGoods_iff (f : File) (k : Person) (t : Moment) (a : Exchange.Case) :
    commonGoods f k t a = true ↔
    a.p.second.debtor ∈ f.group.payers.ids ∧
    oneSale f a = true ∧ a.p.first.conduct = .doAct ∧ (∃ n, a.p.first.object = .thing n) ∧
    (∃ n, f.object = .money n) ∧ a.p.second = f.route a.p.second.debtor k ∧
    Exchange.Available a a.p.second.debtor .suspend t false ∧
    ∀ d ∈ f.group.payers.ids, Received (f.route d k) t a.xs 0 := by
  simp [commonGoods,supply,List.all_eq_true,received_iff,and_assoc]

theorem allBuyers (f : File) (t : Moment) (p q : Person) (r : Reason) (a : Exchange.Case)
    (h : owns f t p r = true) (s : r.belongs = .shared) (z : r.point = .goods a)
    (other : q ∈ f.group.payers.ids) : owns f t q r = true := by
  apply joint f t p q r h s other
  have v := ((owns_iff ..).mp h).2.2.2.2.2.2
  simpa [ground,s,z] using v

inductive Form where | objection | counterclaim
  deriving Repr, DecidableEq
def belongs (f : File) (t : Moment) (p : Person) (r : Reason) (_form : Form) := owns f t p r
theorem filing (f : File) (t : Moment) (p : Person) (r : Reason) :
    belongs f t p r .objection = belongs f t p r .counterclaim := rfl

inductive Version where | clauseAlone | withBan | ownOnly
  deriving Repr, DecidableEq
structure Security where
  secured : Person
  guarantor : Person
  holder : Person
  debt : Key
  deal : Deal
  effective : Bool
  restriction : Bool
  transferable : Bool := true
  deriving Repr, DecidableEq

def binds (f : File) (p : Person) (a : Security) (r : Reason) :=
  a.debt == f.key && a.deal == f.deal && a.holder == r.against && a.guarantor == p &&
    p != a.secured && p != a.holder && a.effective && a.transferable

def borrowing (v : Version) (f : File) (t : Moment) (p : Person) (a : Security) (r : Reason) :=
  binds f p a r && owns f t a.secured r &&
    (v == .withBan || (v == .clauseAlone && !a.restriction))

theorem borrowing_iff (v : Version) (f : File) (t : Moment) (p : Person) (a : Security) (r : Reason) :
    borrowing v f t p a r = true ↔
      a.debt = f.key ∧ a.deal = f.deal ∧ a.holder = r.against ∧ a.guarantor = p ∧
      p ≠ a.secured ∧ p ≠ a.holder ∧ a.effective = true ∧ a.transferable = true ∧ Own f t a.secured r ∧
      (v = .withBan ∨ v = .clauseAlone ∧ a.restriction = false) := by
  simp [borrowing,binds,owns_iff,and_assoc]

def raisePoint (v : Version) (f : File) (t : Moment) (p : Person)
    (a : Option Security) (r : Reason) :=
  owns f t p r || a.any (fun g => borrowing v f t p g r)

theorem either (v : Version) (f : File) (t : Moment) (p : Person)
    (a : Option Security) (r : Reason) :
    raisePoint v f t p a r = true ↔
      Own f t p r ∨ ∃ g, a = some g ∧ borrowing v f t p g r = true := by
  cases a <;> simp [raisePoint,Option.any,owns_iff]

end Dogma.Plural.Defence
