import Dogma.TermRevisionDecision
import Dogma.FaithRent





set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind
open TermRevision

inductive Span where
  | duration | shift | extension | unspecified
  deriving Repr, DecidableEq

inductive Form where
  | express | implicitGrant
  deriving Repr, DecidableEq

inductive Construction where
  | expressOnly | allowImplied
  deriving Repr, DecidableEq

structure View where
  construction : Construction
  unspecified : TermRevision.Scale
  fee : Scope
  deriving Repr, DecidableEq




inductive Provision where
  | change (amount : Faith.Authority) (span : Span)
  | warning (wait : Faith.Authority) (canChangePrior : Bool)
  | withdrawal
  deriving Repr, DecidableEq

def Provision.act : Provision → Act
  | .withdrawal => .leave
  | _ => .alter

structure Document where
  pact : Pact
  provision : Provision
  form : Form
  deriving Repr, DecidableEq

inductive Request where
  | price (units : Nat)
  | revise (edit : Edit)
  | warning (prior : Bool) (days : Nat)
  | withdraw
  deriving Repr, DecidableEq

def InBand (l : Faith.Authority) (n : Nat) :=
  l = .open ∨ ∃ lo hi, l = .band lo hi ∧ lo ≤ n ∧ n ≤ hi

theorem band_iff (l n) : Faith.within l n = true ↔ InBand l n := by
  cases l <;> simp [InBand, Faith.within, and_assoc]

def scale (v : View) : Span → TermRevision.Scale
  | .unspecified => v.unspecified
  | .duration => .duration
  | .shift | .extension => .shift

def forward (s : Span) (a : State) (e : Edit) :=
  match e with
  | .term n | .both n _ => s != .extension || decide (a.days < n)
  | .condition _ => true

def Direction (s : Span) (a : State) : Edit → Prop
  | .term n | .both n _ => s = .extension → a.days < n
  | .condition _ => True

theorem forward_iff (s a e) : forward s a e = true ↔ Direction s a e := by
  cases e <;> cases s <;> simp [forward, Direction]



def admits (v : View) (d : Document) (r : Request) : Bool :=
  let p := d.pact
  match d.provision, r with
  | .change l _, .price n =>
    Origin.money p.debt.object && decide (0 < n) && n != p.debt.units && Faith.within l n
  | .change _ s, .revise e =>
    fits (scale v s) p.limits p.current e && forward s p.current e
  | .warning l toggle, .warning b n =>
    Faith.within l n && (toggle || b == p.prior) && (n != p.lag || b != p.prior)
  | .withdrawal, .withdraw => true
  | _, _ => false

def Covers (v : View) (d : Document) (r : Request) : Prop :=
  let p := d.pact
  match d.provision, r with
  | .change l _, .price n =>
    (∃ c, p.debt.object = .money c) ∧ 0 < n ∧ n ≠ p.debt.units ∧ InBand l n
  | .change _ s, .revise e =>
    Within (scale v s) p.limits p.current e ∧ Direction s p.current e
  | .warning l toggle, .warning b n =>
    InBand l n ∧ (toggle = true ∨ b = p.prior) ∧ (n ≠ p.lag ∨ b ≠ p.prior)
  | .withdrawal, .withdraw => True
  | _, _ => False

theorem admits_iff (v d r) : admits v d r = true ↔ Covers v d r := by
  cases h : d.provision <;> cases r <;>
    simp [admits, Covers, h, Origin.money_iff, band_iff, fits_iff, forward_iff, and_assoc]



theorem extension_iff (v d l lo hi n)
    (s : d.provision = .change l .extension)
    (p : d.pact.limits.period = .band lo hi) :
    admits v d (.revise (.term n)) = true ↔
      d.pact.current.days < n ∧ d.pact.current.days + lo ≤ n ∧
        n ≤ d.pact.current.days + hi := by
  simp [admits_iff, Covers, s, scale, Within, InRange, Direction, p, and_assoc]
  omega

theorem price_iff (v d s lo hi n) (g : d.provision = .change (.band lo hi) s) :
    admits v d (.price n) = true ↔
      (∃ c, d.pact.debt.object = .money c) ∧ 0 < n ∧ n ≠ d.pact.debt.units ∧
      lo ≤ n ∧ n ≤ hi := by
  simp [admits_iff, Covers, g, ← band_iff, Faith.within]



structure Message where
  routing : Notice
  edition : Key
  previous : Document
  request : Request
  deriving Repr, DecidableEq

abbrev Pair := (Person × Document) × (Person × Document)

structure Case where
  q : Question
  signed : Item Pair
  selected : Item Message
  mailbox : List (Item Message)
  events : List Fees.Terms.Condition
  paid : List (Item Delivery)
  cut : Moment
  reasonable : Bool
  prohibitions : List Rule
  deriving Repr, DecidableEq

def Case.doc (x : Case) := x.signed.what.1.2
def Case.req (x : Case) := x.selected.what.request
def header (e : Item Message) : Item Notice := ⟨e.uid, e.deal, e.time, e.what.routing⟩
def erase (p : Person × Document) := (p.1, p.2.pact)




def Case.file (x : Case) : File :=
  let w := x.selected.what
  let e := match w.request with
    | .revise edit => edit
    | _ => Edit.term w.previous.pact.current.days
  ⟨x.q, ⟨x.signed.uid, x.signed.deal, x.signed.time,
      erase x.signed.what.1, erase x.signed.what.2⟩,
    ⟨header x.selected, w.edition, w.previous.pact.debt, w.previous.pact.current, e⟩,
    x.events, ⟨x.mailbox.map header, x.doc.pact.lag, x.reasonable, x.paid, x.cut⟩,
    x.prohibitions⟩

def signed (x : Case) :=
  endorsed x.file && x.signed.what.2.2 == x.doc && x.signed.time.through x.cut

def Endorsed (x : Case) :=
  x.signed.deal = x.q.c.deal ∧ x.doc.pact.sides = x.q.c ∧
  x.signed.what.1 = (x.q.c.first.id, x.doc) ∧ x.signed.what.2 = (x.q.c.second.id, x.doc) ∧
  x.q.c.first.id ≠ x.q.c.second.id ∧ x.signed.time.through x.cut = true

theorem signed_iff (x) : signed x = true ↔ Endorsed x := by
  simp only [signed, endorsed, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]
  change (x.signed.deal = x.q.c.deal ∧ x.doc.pact.sides = x.q.c ∧
    x.signed.what.1.1 = x.q.c.first.id ∧
    erase x.signed.what.2 = (x.q.c.second.id, x.doc.pact) ∧
    x.q.c.first.id ≠ x.q.c.second.id ∧ x.signed.what.2.2 = x.doc ∧
    x.signed.time.through x.cut = true) ↔ _
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    have k := congrArg Prod.fst d
    exact ⟨a,b,Prod.ext c rfl,Prod.ext k f,e,g⟩
  · rintro ⟨a,b,c,d,e,f⟩
    have k := congrArg Prod.snd d
    exact ⟨a,b,congrArg Prod.fst c,congrArg erase d,e,k,f⟩



def power (v : View) (x : Case) :=
  signed x && (x.doc.form == Form.express || v.construction == Construction.allowImplied) &&
  x.q.act == x.doc.provision.act && x.doc.pact.prior == x.q.prior &&
  decide (x.doc.pact.source ∈ grounds .notAll x.q)

def Entitled (v : View) (x : Case) :=
  Endorsed x ∧ (x.doc.form = .express ∨ v.construction = .allowImplied) ∧
  x.q.act = x.doc.provision.act ∧ x.doc.pact.prior = x.q.prior ∧
  Power .notAll x.q x.doc.pact.source

theorem power_iff (v x) : power v x = true ↔ Entitled v x := by
  simp only [power, Entitled, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    signed_iff, decide_eq_true_eq, grounds_iff, and_assoc]

def authorized (v : View) (x : Case) :=
  power v x && identifies x.file && x.selected.what.previous == x.doc && admits v x.doc x.req

def Authorized (v : View) (x : Case) :=
  Entitled v x ∧ Identified x.file ∧ x.selected.what.previous = x.doc ∧ Covers v x.doc x.req

theorem authorized_iff (v x) : authorized v x = true ↔ Authorized v x := by
  simp only [authorized, Authorized, Bool.and_eq_true, power_iff, identifies_iff,
    beq_iff_eq, admits_iff, and_assoc]

end Dogma.Unilateral.AmendmentKind
