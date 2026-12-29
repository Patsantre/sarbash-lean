import Dogma.SecurityInKindSeries
import Dogma.TenderDeposit




set_option autoImplicit false
namespace Dogma.SecuritiesPerformance
open Cession SecurityInKind



inductive Origin where
  | contract (concluded : Evidence)
  | law (applicable circumstances : Evidence)
  deriving DecidableEq, Repr

structure Grant where
  debt : Bond
  provider : Person
  role : Use
  origin : Origin
  limit : Nat
  natural : Personal.Promise.Natural.Terms
  exceptions : List Personal.Exceptions.Clause

  ordinaryRules : Evidence

structure Wallet where
  account : Key
  holder : Person
  deriving DecidableEq, Repr



structure Holding where
  issue : Key
  bookEntrySecurity : Evidence
  debit : Wallet
  credit : Wallet
  asOf : Moment
  available : Nat
  ownership : Evidence
  disposal : Evidence
  deriving DecidableEq, Repr

structure Case where
  view : Reading
  cover : Cover
  original : Right
  born : Moment
  defaultAt : Option Moment
  grant : Item Grant
  stock : Holding


  prior : List (Item Delivery)



inductive PurposeOfOrder where
  | pay (forDebt : Key)
  | cede (claim : Key)
  | unresolved
  deriving DecidableEq, Repr

structure Posting where
  forEvent : Key
  issue : Key
  purpose : PurposeOfOrder
  debit : Wallet
  credit : Wallet
  units : Nat
  finalEntry : Evidence
  effective : Evidence
  deriving DecidableEq, Repr

structure Lot where
  act : Act
  record : Item Posting
  deriving DecidableEq, Repr

def Case.file (f : Case) : Personal.File := ⟨f.original.b,f.born,f.defaultAt⟩

def grounded (d : Deed) : Origin → Bool
  | .contract a => a == .yes && match d with
    | .surety i _ => Personal.contract i.formation
    | .lien .. => true
  | .law a b => a == .yes && b == .yes && match d with
    | .surety i _ => decide (i.formation = .byLaw true)
    | .lien .. => true

def Grounded (d : Deed) : Origin → Prop
  | .contract a => a = .yes ∧ match d with
    | .surety i _ => Personal.contract i.formation = true
    | .lien .. => True
  | .law a b => a = .yes ∧ b = .yes ∧ match d with
    | .surety i _ => i.formation = .byLaw true
    | .lien .. => True

theorem grounded_iff (d o) : grounded d o = true ↔ Grounded d o := by
  cases d <;> cases o <;> simp [grounded, Grounded, and_assoc]



def termsOK (g : Grant) : Deed → Bool
  | .surety i k =>
    Personal.Exceptions.retains .literal i .title g.exceptions == some true &&
    (k == .ordinary || (g.natural.agreed == .yes && g.natural.possible == .yes))
  | .lien .. => decide (g.exceptions = [])

def TermsOK (g : Grant) : Deed → Prop
  | .surety i k =>
    Personal.Exceptions.retains .literal i .title g.exceptions = some true ∧
    (k = .ordinary ∨ g.natural.agreed = .yes ∧ g.natural.possible = .yes)
  | .lien .. => g.exceptions = []

theorem termsOK_iff (g d) : termsOK g d = true ↔ TermsOK g d := by
  cases d <;> simp [termsOK, TermsOK, Bool.or_eq_true]

def authority (f : Case) (r : Right) (x : Act) :=
  f.grant.uid == f.cover.deed.key && f.grant.deal == f.original.b.deal &&
  f.cover.secured == f.original.b &&
  f.grant.what.limit == f.cover.cap && f.grant.what.ordinaryRules == .yes &&
  grounded f.cover.deed f.grant.what.origin && termsOK f.grant.what f.cover.deed &&
  Personal.now (f.grant.what.debt == f.original.b) f.grant.time x.raw.delivery.time f.file &&
  f.view != .money && route f.view x f.cover.cap f.cover.deed && live r x f.cover.deed

def Authority (f : Case) (r : Right) (x : Act) :=
  f.grant.uid = f.cover.deed.key ∧ f.grant.deal = f.original.b.deal ∧
  f.cover.secured = f.original.b ∧
  f.grant.what.limit = f.cover.cap ∧ f.grant.what.ordinaryRules = .yes ∧
  Grounded f.cover.deed f.grant.what.origin ∧ TermsOK f.grant.what f.cover.deed ∧
  f.grant.what.debt = f.original.b ∧ f.grant.time.through x.raw.delivery.time = true ∧
  (∃ u, f.defaultAt = some u ∧ f.born.through u = true ∧ u.through x.raw.delivery.time = true) ∧
  f.view ≠ .money ∧ Route f.view x f.cover.cap f.cover.deed ∧ Live r x f.cover.deed

theorem authority_iff (f r x) : authority f r x = true ↔ Authority f r x := by
  simp [authority, Authority, grounded_iff, termsOK_iff, Personal.available, Case.file,
    route_iff, live_iff, and_assoc]



def parties (f : Case) (r : Right) (x : Act) (t : Moment) :=
  base f.cover r x t && f.grant.what.provider == x.move.next &&
  f.grant.what.role == x.purpose.role && x.purpose.event == x.raw.delivery.uid &&
  x.purpose.debtor == r.b.debtor && x.purpose.instrument == f.cover.deed.key &&
  f.cover.deed.key == x.move.id && f.cover.deed.key != r.b.key

def Parties (f : Case) (r : Right) (x : Act) (t : Moment) :=
  Base f.cover r x t ∧ f.grant.what.provider = x.move.next ∧
  f.grant.what.role = x.purpose.role ∧ x.purpose.event = x.raw.delivery.uid ∧
  x.purpose.debtor = r.b.debtor ∧ x.purpose.instrument = f.cover.deed.key ∧
  f.cover.deed.key = x.move.id ∧ f.cover.deed.key ≠ r.b.key

theorem parties_iff (f r x t) : parties f r x t = true ↔ Parties f r x t := by
  simp [parties, Parties, base_iff, and_assoc]



def title (f : Case) (r : Right) (x : Act) :=
  Deposit.asset r.b (some f.stock.issue) == .securities &&
  f.stock.issue != r.b.key && f.stock.issue != f.cover.deed.key &&
  f.cover.unit == r.b.object && f.stock.bookEntrySecurity == .yes &&
  f.stock.ownership == .yes && f.stock.disposal == .yes &&
  f.stock.debit.holder == x.move.next && f.stock.credit.holder == r.b.creditor &&
  f.stock.debit.account != f.stock.credit.account && f.stock.asOf.through x.raw.delivery.time

def Title (f : Case) (r : Right) (x : Act) :=
  r.b.object = .right f.stock.issue ∧ f.stock.issue ≠ r.b.key ∧
  f.stock.issue ≠ f.cover.deed.key ∧ f.cover.unit = r.b.object ∧
  f.stock.bookEntrySecurity = .yes ∧ f.stock.ownership = .yes ∧ f.stock.disposal = .yes ∧
  f.stock.debit.holder = x.move.next ∧ f.stock.credit.holder = r.b.creditor ∧
  f.stock.debit.account ≠ f.stock.credit.account ∧ f.stock.asOf.through x.raw.delivery.time = true

theorem asset_iff (b : Bond) (i : Key) :
    Deposit.asset b (some i) = .securities ↔ b.object = .right i := by
  cases h : b.object <;> simp [Deposit.asset, h]
  exact eq_comm

theorem title_iff (f r x) : title f r x = true ↔ Title f r x := by
  simp [title, Title, asset_iff, and_assoc]



def transfer (f : Case) (r : Right) (u : Lot) :=
  u.record.what.forEvent == u.act.raw.delivery.uid && u.record.deal == r.b.deal &&
  u.record.time == u.act.raw.delivery.time &&
  u.record.what.purpose == .pay r.b.key && u.record.what.issue == f.stock.issue &&
  u.record.what.debit == f.stock.debit && u.record.what.credit == f.stock.credit &&
  u.record.what.finalEntry == .yes && u.record.what.effective == .yes

def Transfer (f : Case) (r : Right) (u : Lot) :=
  u.record.what.forEvent = u.act.raw.delivery.uid ∧ u.record.deal = r.b.deal ∧
  u.record.time = u.act.raw.delivery.time ∧
  u.record.what.purpose = .pay r.b.key ∧ u.record.what.issue = f.stock.issue ∧
  u.record.what.debit = f.stock.debit ∧ u.record.what.credit = f.stock.credit ∧
  u.record.what.finalEntry = .yes ∧ u.record.what.effective = .yes

theorem transfer_iff (f r u) : transfer f r u = true ↔ Transfer f r u := by
  simp [transfer, Transfer, and_assoc]

def satisfaction (u : Lot) :=
  SecurityInKind.received u.act && u.act.conforming == .yes &&
  u.record.what.units == u.act.raw.delivery.what.units &&
  u.record.what.units == u.act.raw.attributed

def Satisfaction (u : Lot) :=
  AcceptedHere u.act ∧ u.act.conforming = .yes ∧
  u.record.what.units = u.act.raw.delivery.what.units ∧
  u.record.what.units = u.act.raw.attributed

theorem satisfaction_iff (u) : satisfaction u = true ↔ Satisfaction u := by
  simp [satisfaction, Satisfaction, SecurityInKind.received_iff, and_assoc]

def within (f : Case) (r : Right) (used n : Nat) :=
  unchanged f.cover.limits r n &&
  decide (r.b.units + used ≤ f.original.b.units ∧ n ≤ r.b.units ∧
    used+n ≤ f.cover.cap ∧ used+n ≤ f.stock.available)

def Within (f : Case) (r : Right) (used n : Nat) :=
  Unchanged f.cover.limits r n ∧ r.b.units + used ≤ f.original.b.units ∧
  n ≤ r.b.units ∧ used+n ≤ f.cover.cap ∧ used+n ≤ f.stock.available

theorem within_iff (f r used n) : within f r used n = true ↔ Within f r used n := by
  simp [within, Within, unchanged_iff]



structure Checks where
  source : Bool
  persons : Bool
  holding : Bool
  registered : Bool
  accepted : Bool
  capacity : Bool
  deriving Repr, DecidableEq

def inspectLot (f : Case) (t : Moment) (r : Right) (used : Nat) (u : Lot) : Checks :=
  ⟨authority f r u.act, parties f r u.act t, title f r u.act,
   transfer f r u, satisfaction u, within f r used u.act.raw.attributed⟩

def Checks.pass (a : Checks) :=
  a.source && a.persons && a.holding && a.registered && a.accepted && a.capacity

def Eligible (f : Case) (t : Moment) (r : Right) (used : Nat) (u : Lot) :=
  Authority f r u.act ∧ Parties f r u.act t ∧ Title f r u.act ∧ Transfer f r u ∧
  Satisfaction u ∧ Within f r used u.act.raw.attributed

theorem inspect_iff (f t r used u) :
    (inspectLot f t r used u).pass = true ↔ Eligible f t r used u := by
  simp only [inspectLot, Checks.pass, Eligible, Bool.and_eq_true, authority_iff,
    parties_iff, title_iff, transfer_iff, satisfaction_iff, within_iff, and_assoc]

def step (f : Case) (t : Moment) (r : Right) (used : Nat) (u : Lot) :=
  if (inspectLot f t r used u).pass then some (award f.cover r used u.act) else none

def Due (f : Case) (t : Moment) (r : Right) (used : Nat) (u : Lot) (z : Award) :=
  Eligible f t r used u ∧ Effect f.cover r used u.act z

theorem step_iff (f t r used u z) :
    step f t r used u = some z ↔ Due f t r used u z := by
  unfold step Due
  rw [← inspect_iff]
  split
  · rename_i h
    have cap := ((inspect_iff ..).mp h).2.2.2.2.2.2.2.2.1
    rw [Option.some.injEq, effect_iff _ _ _ _ _ cap, and_iff_right h]
  · rename_i h
    simp [h]

theorem noStep_iff (f t r used u) :
    step f t r used u = none ↔ ¬ Eligible f t r used u := by
  simp [step, ← inspect_iff]


variable {f : Case} {t : Moment} {r : Right} {used : Nat} {u : Lot} {z : Award}

theorem extent (h : Due f t r used u z) :
    0 < u.act.raw.attributed ∧ z.share.acquired.b.units = u.act.raw.attributed ∧
    z.share.prior.b.units + u.act.raw.attributed = r.b.units ∧
    used + u.act.raw.attributed + z.free = f.cover.cap ∧
    used + u.act.raw.attributed ≤ f.stock.available ∧
    (z.share.prior.b.units = 0 ↔ u.act.raw.attributed = r.b.units) ∧
    (z.free = 0 ↔ used + u.act.raw.attributed = f.cover.cap) := by
  obtain ⟨⟨_,⟨⟨_,_,_,_,_,_,paid,_⟩,_⟩,_,_,_,⟨_,_,le,_,stock⟩⟩,_,s,room⟩ := h
  have pos : 0 < u.act.raw.attributed := paid.2.2.2.2.2.2.2.1
  have e : z.share.acquired.b.units = u.act.raw.attributed := by rw [s.2.1]
  have q := (remains _ _ _ _ s le).1
  exact ⟨pos,e,by omega,room,stock,by omega,by omega⟩


theorem credited (h : Due f t r used u z) :
    ∃ d, u.act.stage = .accepted d u.record.what.units ∧ d.what.finalReceipt = .yes ∧
      d.what.byWhom = r.b.creditor ∧ u.record.time.through d.time = true ∧
      z.share.atDate = d.time ∧ z.share.acquired.b.units = u.record.what.units ∧
      ∃ k, u.act.known = some k ∧ d.time.through k = true ∧ k.through t = true := by
  obtain ⟨⟨_,⟨⟨⟨k,known,q,l⟩,_,m,_⟩,_⟩,_,⟨_,_,tm,_⟩,
    ⟨⟨d,n,stage,_,delivery,date,_,_,_,_,who,ok,lo,hi⟩,_,units,amount⟩,_⟩,_,s,_⟩ := h
  have equal : n = u.record.what.units := by omega
  subst n
  exact ⟨d,stage,ok,who.trans m.2.2.2.1.symm,tm.symm ▸ delivery,
    s.2.2.2.trans date.symm,by rw [s.2.1]; exact amount.symm,k,known,date.symm ▸ q,l⟩


theorem directions (h : Due f t r used u z) :
    u.record.what.issue ≠ z.share.acquired.b.key ∧
    u.record.what.purpose = .pay z.share.acquired.b.key ∧
    z.share.acquired.b.object = .right u.record.what.issue ∧
    u.record.what.debit.holder = z.share.acquired.b.creditor ∧
    u.record.what.credit.holder = z.share.prior.b.creditor ∧
    z.share.acquired.b.creditor = u.act.raw.delivery.what.giver ∧
    z.share.acquired.b.creditor ≠ r.b.debtor ∧
    z.share.acquired.b.creditor ≠ r.b.creditor ∧
    z.share.acquired.b.debtor = r.b.debtor ∧
    z.share.acquired.b.source = r.b.source ∧ z.share.acquired.b.basis = r.b.basis ∧
    z.share.acquired.terms = r.terms ∧ z.share.source = f.grant.uid := by
  obtain ⟨⟨⟨id,_⟩,⟨⟨_,_,m,_,_,_,p,_⟩,_,_,_,_,_,key,_⟩,
    ⟨obj,diff,_,_,_,_,_,deb,cred,_⟩,⟨_,_,_,what,issue,a,b,_⟩,_⟩,
    _,⟨prior,new,src,_⟩,_⟩ := h
  rw [prior,new,issue,a,b]
  obtain ⟨_,_,md,mk,kn,dn,_⟩ := m
  exact ⟨diff,what,obj,deb,cred,p.2.2.2.2.1.symm,
    fun e => dn (md.symm.trans e.symm),fun e => kn (mk.symm.trans e.symm),
    rfl,rfl,rfl,rfl,src.trans (key.symm.trans id.symm)⟩

theorem providers (h : Due f t r used u z) :
    (u.act.purpose.role = .surety ∧
      z.cause = .expense (.surety f.cover.secured z.share.acquired.b.creditor) (posted u.act)) ∨
    (u.act.purpose.role = .pledger ∧
      z.cause = .expense (.pledger f.cover.secured z.share.acquired.b.creditor) (posted u.act)) := by
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,route',_⟩,⟨⟨_,_,_,_,_,support,_⟩,_⟩,_⟩,cause,s,_⟩ := h
  rw [cause,s.2.1]
  cases eq : f.cover.deed <;> rw [eq] at support route'
  · exact .inl ⟨route'.1,by simp only [Deed.funding,support.2.1]⟩
  · exact .inr ⟨route'.1,by simp only [Deed.funding,support.2.1]⟩

theorem part (h : Due f t r used u z) (left : z.share.prior.b.units ≠ 0) :
    f.cover.limits.nonCashRestriction = false ∧ f.cover.limits.divisible = true ∧
    f.cover.limits.greaterBurden = false := by
  have obj := h.1.2.2.1.1
  rcases h.1.2.2.2.2.2.1.1.2.2.2 with whole | ⟨⟨c,cash⟩,_⟩ | ⟨_,ok⟩
  · exact False.elim (left ((extent h).2.2.2.2.2.1.mpr whole))
  · simp [obj] at cash
  · exact ok

theorem noCession (f t r used u k) (c : u.record.what.purpose = .cede k) :
    step f t r used u = none := by
  apply (noStep_iff ..).mpr
  intro ok
  have p := ok.2.2.2.1.2.2.2.1
  rw [c] at p
  contradiction

theorem noSelf (f t r used u) (same : u.record.what.issue = r.b.key) :
    step f t r used u = none := by
  apply (noStep_iff ..).mpr
  intro ok
  exact ok.2.2.1.2.1 (ok.2.2.2.1.2.2.2.2.1.symm.trans same)

theorem Due.recorded (h : Due f t r used u z) :
    z.share.acquired.b.units = u.record.what.units :=
  (extent h).2.1.trans h.1.2.2.2.2.1.2.2.2.symm



theorem grounds (h : Due f t r used u z) :
    (f.view = .direct ∧ u.act.purpose.special = .yes) ∨
    (f.view = .material ∧ f.grant.what.origin = .contract .yes ∧
     f.grant.what.natural.agreed = .yes ∧ f.grant.what.natural.possible = .yes ∧
     ∃ i, f.cover.deed = .surety i .inKind ∧ Personal.contract i.formation = true ∧
       i.totalPaymentLimit = none) := by
  obtain ⟨_,_,_,_,_,src,terms,_,_,_,mode,way,_⟩ := h.1.1
  cases v : f.view with
  | money => exact False.elim (mode v)
  | direct =>
    left
    refine ⟨rfl,?_⟩
    cases d : f.cover.deed <;> simp [Route,v,d] at way
    · exact way.2.2.1
    · exact way.2
  | material =>
    right
    cases d : f.cover.deed with
    | lien => simp [Route,v,d] at way
    | surety i kind =>
      rw [d] at terms src
      simp only [Route,v,d] at way
      obtain ⟨_,rfl,written,limit⟩ := way
      have a : f.grant.what.origin = .contract .yes := by
        cases e : f.grant.what.origin with
        | contract ok =>
          rw [e] at src
          rw [src.1]
        | law a b =>
          rw [e] at src
          have byLaw : i.formation = .byLaw true := src.2.2
          simp [byLaw,Personal.contract] at written
      have x := terms.2.resolve_left (by decide)
      exact ⟨rfl,a,x.1,x.2,i,rfl,written,limit⟩


theorem exclusive {v w : Reading} {y : Award}
    (a : step {f with view:=v} t r used u = some z)
    (b : step {f with view:=w} t r used u = some y) : v = w ∧ z = y := by
  have l := (step_iff ..).mp a
  have k := (step_iff ..).mp b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,nv,av,_⟩ := l.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,nw,aw,_⟩ := k.1.1
  have eq : v = w := by
    cases v <;> cases w <;> try rfl
    all_goals try exact False.elim (nv rfl)
    all_goals try exact False.elim (nw rfl)
    all_goals cases d : f.cover.deed <;> simp [Route,d] at av aw
    all_goals simp [av.2.1] at aw
  subst w
  exact ⟨rfl, Option.some.inj (a.symm.trans b)⟩

end Dogma.SecuritiesPerformance
