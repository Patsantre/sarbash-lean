import Dogma.PaymentTrials
import Dogma.LateAcceptance




set_option autoImplicit false
namespace Dogma.SecurityInKind
open Cession
open Personal (Instrument)


inductive Deed where
  | surety (i : Instrument) (kind : Personal.Promise.Kind)
  | lien (p : Personal.Transfer.Pledge) (valid : Evidence) (start stop : Moment)

def Deed.key : Deed → Key
  | .surety i _ => i.id
  | .lien p .. => p.id

def Deed.funding (b : Bond) : Deed → Funding
  | .surety i _ => .surety b i.surety
  | .lien p .. => .pledger b p.provider



structure Cover where
  deed : Deed
  secured : Bond
  unit : Object
  cap : Nat
  limits : Replacement.Limits

inductive Use where
  | surety | pledger | realization | own | unresolved
  deriving DecidableEq, Repr




structure Purpose where
  event : Key
  instrument : Key
  debtor : Person
  role : Use
  special : Evidence
  deriving DecidableEq, Repr

inductive Stage where
  | offered | handed | accepted (d : Item Accepted.Decision) (taken : Nat)
  deriving DecidableEq, Repr




structure Act where
  move : Move
  raw : Receipt
  offeredAt : Moment
  stage : Stage
  purpose : Purpose
  triggered : Evidence
  conforming : Evidence
  known : Option Moment
  deriving DecidableEq, Repr



def posted (x : Act) : Receipt :=
  {x.raw with delivery:={x.raw.delivery with time:=x.move.date}}

def entry (c : Cover) (x : Act) : Event :=
  ⟨x.move,.expense (c.deed.funding c.secured) (posted x),x.known⟩

def received (x : Act) : Bool :=
  match x.stage with
  | .accepted d n =>
    x.offeredAt.through x.raw.delivery.time && x.raw.delivery.time.through d.time &&
    d.time == x.move.date && d.uid != x.raw.delivery.uid && d.deal == x.move.deal &&
    d.what.forEvent == x.raw.delivery.uid && d.what.debt == x.move.key &&
    d.what.byWhom == x.move.old && d.what.finalReceipt == .yes &&
    decide (x.raw.attributed ≤ n ∧ n ≤ x.raw.delivery.what.units)
  | _ => false

def AcceptedHere (x : Act) :=
  ∃ d n, x.stage = .accepted d n ∧ x.offeredAt.through x.raw.delivery.time = true ∧
    x.raw.delivery.time.through d.time = true ∧ d.time = x.move.date ∧
    d.uid ≠ x.raw.delivery.uid ∧ d.deal = x.move.deal ∧ d.what.forEvent = x.raw.delivery.uid ∧
    d.what.debt = x.move.key ∧ d.what.byWhom = x.move.old ∧ d.what.finalReceipt = .yes ∧
    x.raw.attributed ≤ n ∧ n ≤ x.raw.delivery.what.units

theorem received_iff (x) : received x = true ↔ AcceptedHere x := by
  cases h : x.stage <;> simp [received,AcceptedHere,h,and_assoc]




inductive Reading where | money | material | direct
  deriving DecidableEq, Repr

def tangible : Object → Bool
  | .thing _ | .work _ | .service _ => true
  | _ => false

theorem tangible_iff (o : Object) : tangible o = true ↔
    (∃ k, o = Object.thing k) ∨ (∃ k, o = Object.work k) ∨ (∃ k, o = Object.service k) := by
  cases o <;> simp [tangible]

def form (v : Reading) (o : Object) :=
  match v with
  | .money => Foreign.money o
  | _ => tangible o

def Form (v : Reading) (o : Object) : Prop :=
  match v with
  | .money => ∃ k, o = Object.money k
  | _ => (∃ k, o = Object.thing k) ∨ (∃ k, o = Object.work k) ∨ (∃ k, o = Object.service k)

theorem form_iff (v o) : form v o = true ↔ Form v o := by
  cases v <;> first | exact Foreign.money_iff _ | exact tangible_iff _



def route (v : Reading) (x : Act) (cap : Nat) : Deed → Bool
  | .surety i k =>
    x.purpose.role == .surety &&
      match v with
      | .money => k == .ordinary && i.totalPaymentLimit.all (cap == ·)
      | .material => k == .inKind && Personal.contract i.formation && i.totalPaymentLimit.isNone
      | .direct => k == .ordinary && x.purpose.special == .yes && i.totalPaymentLimit.isNone
  | .lien .. => x.purpose.role == .pledger &&
      (v == .money || (v == .direct && x.purpose.special == .yes))

def Route (v : Reading) (x : Act) (cap : Nat) : Deed → Prop
  | .surety i k =>
    x.purpose.role = .surety ∧
      match v with
      | .money => k = .ordinary ∧ ∀ n, i.totalPaymentLimit = some n → cap = n
      | .material => k = .inKind ∧ Personal.contract i.formation = true ∧ i.totalPaymentLimit = none
      | .direct => k = .ordinary ∧ x.purpose.special = .yes ∧ i.totalPaymentLimit = none
  | .lien .. => x.purpose.role = .pledger ∧
      (v = .money ∨ v = .direct ∧ x.purpose.special = .yes)

theorem route_iff (v x cap a) : route v x cap a = true ↔ Route v x cap a := by
  cases a with
  | surety i k => cases v <;> cases h : i.totalPaymentLimit <;> simp [route,Route,h,Option.all]
  | lien => simp [route,Route]

def frame (i : Instrument) (r : Right) (x : Act) : Personal.Promise.Frame :=
  ⟨i,r.b,x.triggered == .yes,none,0,0⟩



def live (r : Right) (x : Act) : Deed → Bool
  | .surety i _ => Personal.Promise.eligible (frame i r x) && i.covers .principal &&
      decide (i.effectiveFrom ≤ x.move.date.day) && i.activeOn x.move.date.day &&
      decide (i.effectiveFrom ≤ x.raw.delivery.time.day) && i.activeOn x.raw.delivery.time.day
  | .lien p valid a b => valid == .yes && p.secured == r.b.key &&
      x.move.date.inside a b && x.raw.delivery.time.inside a b && x.triggered == .yes

def Live (r : Right) (x : Act) : Deed → Prop
  | .surety i _ =>
    Personal.Founded i ∧ x.triggered = .yes ∧ r.b.debtor = i.debtor ∧
    r.b.creditor = i.creditor ∧ (i.scope = .specified r.b.key ∨ i.scope = .allExistingAndFuture) ∧
    i.covers .principal = true ∧ i.effectiveFrom ≤ x.move.date.day ∧ i.activeOn x.move.date.day = true ∧
    i.effectiveFrom ≤ x.raw.delivery.time.day ∧ i.activeOn x.raw.delivery.time.day = true
  | .lien p valid a b =>
    valid = .yes ∧ p.secured = r.b.key ∧ a.through x.move.date = true ∧
    x.move.date.through b = true ∧ a.through x.raw.delivery.time = true ∧
    x.raw.delivery.time.through b = true ∧ x.triggered = .yes

theorem live_iff (r x a) : live r x a = true ↔ Live r x a := by
  cases a <;> simp [live,Live,Personal.Promise.threshold,frame,Moment.inside,and_assoc]


def base (c : Cover) (r : Right) (x : Act) (t : Moment) :=
  certain (entry c x) t && inspect r x.move t == .pass &&
  supports x.move (c.deed.funding c.secured) && payment r x.move (posted x) &&
  r.b.conduct == .doAct && {c.secured with units:=r.b.units} == r.b

def Base (c : Cover) (r : Right) (x : Act) (t : Moment) :=
  (∃ d, x.known = some d ∧ x.move.date.through d = true ∧ d.through t = true) ∧
  x.move.date.through t = true ∧ Matches r x.move ∧ 0 < r.b.units ∧ r.char = .ordinary ∧
  Support x.move (c.deed.funding c.secured) ∧ Paid r x.move (posted x) ∧
  r.b.conduct = .doAct ∧ {c.secured with units:=r.b.units} = r.b

theorem base_iff (c r x t) : base c r x t = true ↔ Base c r x t := by
  cases h : x.known <;> simp [base,Base,certain,entry,h,Option.any,pass_iff,
    support_iff,paid_iff,and_assoc]



def unchanged (l : Replacement.Limits) (r : Right) (n : Nat) :=
  Replacement.ordinary l r.b n && Replacement.separate r.b r.terms &&
    Replacement.related l r.terms == r.terms.security

def Unchanged (l : Replacement.Limits) (r : Right) (n : Nat) :=
  Replacement.Follows l r.b n ∧
  (∀ i, r.terms.interestTerms = some i → r.b.key ≠ i) ∧
  (∀ k, r.terms.security = some k → r.b.key ≠ k ∧ r.terms.interestTerms ≠ some k) ∧
  Replacement.related l r.terms = r.terms.security

theorem unchanged_iff (l r n) : unchanged l r n = true ↔ Unchanged l r n := by
  simp [unchanged,Unchanged,Replacement.admissible_iff,Replacement.separate_iff,and_assoc]

def check (v : Reading) (c : Cover) (r : Right) (used : Nat) (x : Act) :=
  form v r.b.object && route v x c.cap c.deed && live r x c.deed &&
  x.purpose.event == x.raw.delivery.uid && x.purpose.debtor == r.b.debtor &&
  x.purpose.instrument == c.deed.key && c.deed.key == x.move.id &&
  c.deed.key != r.b.key && c.unit == r.b.object && x.conforming == .yes && received x &&
  unchanged c.limits r x.raw.attributed &&
  decide (r.b.units + used ≤ c.secured.units ∧ x.raw.attributed ≤ r.b.units ∧
    used + x.raw.attributed ≤ c.cap)

def Conditions (v : Reading) (c : Cover) (r : Right) (used : Nat) (x : Act) :=
  Form v r.b.object ∧ Route v x c.cap c.deed ∧ Live r x c.deed ∧
  x.purpose.event = x.raw.delivery.uid ∧ x.purpose.debtor = r.b.debtor ∧
  x.purpose.instrument = c.deed.key ∧ c.deed.key = x.move.id ∧
  c.deed.key ≠ r.b.key ∧ c.unit = r.b.object ∧ x.conforming = .yes ∧ AcceptedHere x ∧
  Unchanged c.limits r x.raw.attributed ∧
  r.b.units + used ≤ c.secured.units ∧ x.raw.attributed ≤ r.b.units ∧
  used + x.raw.attributed ≤ c.cap

theorem check_iff (v c r used x) : check v c r used x = true ↔ Conditions v c r used x := by
  simp [check,Conditions,form_iff,route_iff,live_iff,received_iff,
    unchanged_iff,and_assoc]

structure Award where
  cause : Basis
  share : Share
  free : Nat
  deriving DecidableEq, Repr

def award (c : Cover) (r : Right) (used : Nat) (x : Act) : Award :=
  ⟨(entry c x).cause,Cession.splitAt r x.move x.raw.attributed,c.cap - (used+x.raw.attributed)⟩

def assess (v : Reading) (c : Cover) (r : Right) (used : Nat) (x : Act) (t : Moment) :=
  if base c r x t && check v c r used x then some (award c r used x) else none

def Effect (c : Cover) (r : Right) (used : Nat) (x : Act) (z : Award) :=
  z.cause = .expense (c.deed.funding c.secured) (posted x) ∧
  Split r x.move x.raw.attributed z.share ∧ used + x.raw.attributed + z.free = c.cap

def Entitled (v : Reading) (c : Cover) (r : Right) (used : Nat) (x : Act) (t : Moment) (z : Award) :=
  Base c r x t ∧ Conditions v c r used x ∧ Effect c r used x z

theorem bounds {v c r used x} (h : Conditions v c r used x) :
    r.b.units + used ≤ c.secured.units ∧ x.raw.attributed ≤ r.b.units ∧
    used + x.raw.attributed ≤ c.cap := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := h
  exact q

theorem effect_iff (c r used x z) (h : used + x.raw.attributed ≤ c.cap) :
    award c r used x = z ↔ Effect c r used x z := by
  cases z
  simp only [Effect,←split_iff,award,entry,Award.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,e⟩
    exact ⟨rfl,rfl,by omega⟩
  · rintro ⟨rfl,rfl,e⟩
    exact ⟨rfl,rfl,by omega⟩

theorem assess_iff (v c r used x t z) :
    assess v c r used x t = some z ↔ Entitled v c r used x t z := by
  unfold assess Entitled
  split
  · rename_i h
    obtain ⟨b,g⟩ := Bool.and_eq_true _ _ |>.mp h
    have a := (check_iff ..).mp g
    rw [Option.some.injEq,effect_iff _ _ _ _ _ (bounds a).2.2]
    simp only [(base_iff ..).mp b,a,true_and]
  · rename_i h
    simp only [Bool.and_eq_true,base_iff,check_iff] at h
    exact iff_of_false (by intro e; cases e) (fun e => h ⟨e.1,e.2.1⟩)

theorem refused_iff (v c r used x t) :
    assess v c r used x t = none ↔ ¬ (Base c r x t ∧ Conditions v c r used x) := by
  unfold assess
  rw [←base_iff,←check_iff,←Bool.and_eq_true]
  split <;> simp_all

variable {v : Reading} {c : Cover} {r : Right} {used : Nat} {x : Act} {t : Moment} {z : Award}



theorem address (h : assess v c r used x t = some z) :
    z.share.acquired.b.creditor = x.raw.delivery.what.giver ∧
    z.share.acquired.b.debtor = x.purpose.debtor ∧
    z.share.prior.b.creditor = x.raw.delivery.what.recipient ∧
    z.share.acquired.b.creditor ≠ z.share.acquired.b.debtor ∧
    z.share.acquired.b.object = x.raw.delivery.what.object ∧
    z.share.acquired.b.source = r.b.source ∧ z.share.acquired.b.basis = r.b.basis ∧
    z.share.acquired.terms = r.terms ∧ z.share.source = c.deed.key ∧
    z.share.atDate = x.move.date ∧
    z.cause = .expense (c.deed.funding c.secured) (posted x) := by
  obtain ⟨⟨_,_,m,_,_,_,p,_⟩,⟨_,_,_,_,deb,_,id,_⟩,e,⟨a,b,u,d⟩,_⟩ :=
    (assess_iff ..).mp h
  obtain ⟨_,_,_,_,g,k,o,_⟩ := p
  rw [a,b]
  exact ⟨g.symm,deb.symm,m.2.2.2.1.trans k.symm,
    fun eq => m.2.2.2.2.2.1 (m.2.2.1.symm.trans eq.symm),o.symm,
    rfl,rfl,rfl,u.trans id.symm,d,e⟩

theorem extent (h : assess v c r used x t = some z) :
    0 < x.raw.attributed ∧ z.share.acquired.b.units = x.raw.attributed ∧
    z.share.acquired.b.units + z.share.prior.b.units = r.b.units ∧
    used + z.share.acquired.b.units + z.free = c.cap ∧
    Personal.Promise.post r.b.units (c.cap-used) x.raw.attributed =
      some ⟨z.share.prior.b.units,z.share.acquired.b.units,z.free⟩ ∧
    (z.share.prior.b.units = 0 ↔ x.raw.attributed = r.b.units) ∧
    (z.free = 0 ↔ used + x.raw.attributed = c.cap) := by
  obtain ⟨⟨_,_,_,_,_,_,p,_⟩,ok,_,s,l⟩ := (assess_iff ..).mp h
  have a : 0 < x.raw.attributed := p.2.2.2.2.2.2.2.1
  have n := (remains _ _ _ _ s (bounds ok).2.1).1
  have b : z.share.acquired.b.units = x.raw.attributed := by rw [s.2.1]
  rw [Personal.Promise.post_iff]
  dsimp only
  exact ⟨a,b,n,by omega,by omega,by omega,by omega⟩

theorem accepted (h : assess v c r used x t = some z) :
    ∃ d n day, x.stage = .accepted d n ∧ d.what.finalReceipt = .yes ∧
      d.what.forEvent = x.raw.delivery.uid ∧ d.what.byWhom = r.b.creditor ∧
      x.raw.attributed ≤ n ∧ n ≤ x.raw.delivery.what.units ∧
      x.offeredAt.through x.raw.delivery.time = true ∧
      x.raw.delivery.time.through d.time = true ∧ z.share.atDate = d.time ∧
      x.known = some day ∧ d.time.through day = true ∧ day.through t = true := by
  obtain ⟨⟨⟨day,k,u,w⟩,_,m,_⟩,⟨_,_,_,_,_,_,_,_,_,_,a,_⟩,_,s,_⟩ :=
    (assess_iff ..).mp h
  obtain ⟨d,n,stage,o,b,time,_,_,uid,_,who,yes,le,amt⟩ := a
  exact ⟨d,n,day,stage,yes,uid,who.trans m.2.2.2.1.symm,le,amt,o,b,
    s.2.2.2.trans time.symm,k,time.symm ▸ u,w⟩

theorem providers (h : assess v c r used x t = some z) :
    (x.purpose.role = .surety ∧
      z.cause = .expense (.surety c.secured z.share.acquired.b.creditor) (posted x)) ∨
    (x.purpose.role = .pledger ∧
      z.cause = .expense (.pledger c.secured z.share.acquired.b.creditor) (posted x)) := by
  obtain ⟨⟨_,_,_,_,_,u,_⟩,⟨_,a,_⟩,e,s,_⟩ := (assess_iff ..).mp h
  rw [e,s.2.1]
  cases g : c.deed with
  | surety i k =>
    rw [g] at u a
    exact .inl ⟨a.1,by simp only [Deed.funding,u.2.1]⟩
  | lien p valid start stop =>
    rw [g] at u a
    exact .inr ⟨a.1,by simp only [Deed.funding,u.2.1]⟩

theorem noSale (v c r used x t) (bad : x.purpose.role = .realization ∨
    x.purpose.role = .own ∨ x.purpose.role = .unresolved) :
    assess v c r used x t = none := by
  cases h : assess v c r used x t with
  | none => rfl
  | some z =>
    rcases providers h with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [a] at bad

theorem divisible (h : assess v c r used x t = some z) (noncash : v ≠ .money)
    (part : z.share.prior.b.units ≠ 0) :
    c.limits.nonCashRestriction = false ∧ c.limits.divisible = true ∧
    c.limits.greaterBurden = false := by
  obtain ⟨_,⟨o,_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,_,a⟩,_⟩,_⟩,_⟩ := (assess_iff ..).mp h
  rcases a with e | ⟨⟨k,e⟩,_⟩ | ⟨_,w⟩
  · exact False.elim (part ((extent h).2.2.2.2.2.1.mpr e))
  · cases v <;> simp [Form,e] at o noncash
  · exact w



theorem stipulated {i : Instrument} {k : Personal.Promise.Kind}
    (h : assess .material c r used x t = some z) (doc : c.deed = .surety i k)
    (cap : r.b.units ≤ c.cap-used) :
    k = .inKind ∧ r.b.units ≤ z.free + x.raw.attributed ∧
    Personal.Promise.demand .inKind (frame i r x) =
      some (Personal.Promise.suit (frame i r x) r.b.object r.b.units) := by
  obtain ⟨⟨_,_,_,pos,_⟩,⟨_,a,l,_⟩,_,_,b⟩ := (assess_iff ..).mp h
  rw [doc] at a l
  obtain ⟨f,g,d,q,s,_⟩ := l
  exact ⟨a.2.1,by omega,(Personal.Promise.experiment ..).mpr
    ⟨(Personal.Promise.threshold _).mpr ⟨f,by simp [frame,g],d,q,s⟩,a.2.2.2,pos,rfl⟩⟩

theorem directGround (h : assess .direct c r used x t = some z) :
    x.purpose.special = .yes ∧ (x.purpose.role = .surety ∨ x.purpose.role = .pledger) := by
  have a := ((assess_iff ..).mp h).2.1.2.1
  cases eq : c.deed <;> rw [eq] at a
  · exact ⟨a.2.2.1,.inl a.1⟩
  · simp [Route] at a
    exact ⟨a.2,.inr a.1⟩


theorem exclusive {w y} (h : assess v c r used x t = some z)
    (g : assess w c r used x t = some y) : v = w ∧ z = y := by
  obtain ⟨o,a,_⟩ := ((assess_iff ..).mp h).2.1
  obtain ⟨p,b,_⟩ := ((assess_iff ..).mp g).2.1
  have same : v = w := by
    cases v <;> cases w <;> try rfl
    all_goals try
      have money : ∃ k, r.b.object = .money k := o
      obtain ⟨k,e⟩ := money
      simp [Form,e] at p
    all_goals try
      have money : ∃ k, r.b.object = .money k := p
      obtain ⟨k,e⟩ := money
      simp [Form,e] at o
    all_goals cases d : c.deed <;> simp [Route,d] at a b
    all_goals simp [a.2.1] at b
  subst w
  exact ⟨rfl,Option.some.inj (h.symm.trans g)⟩

end Dogma.SecurityInKind
