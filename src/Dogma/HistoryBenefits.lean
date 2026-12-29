import Dogma.PledgeReview
import Dogma.PromiseTitle
import Dogma.ForfeitSource




set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits
open Collateral (Case titleOf)
open Forfeit.Writing (Offer samePaper Valid rule)
open Forfeit.Law.File.Source (uniform)
open Obligations.Penalty (Selected)



inductive Material where
  | bare
  | written (a : Offer) (proof : Evidence)
  | statute (s : Forfeit.Law.Statute)



def read (b : Bond) : Material → Option (Option Selected)
  | .bare => some none
  | .written a p =>
      if samePaper a && uniform a && rule .citation a b .delay p == .effective
      then some (some ⟨.contract,a.tariff⟩) else none
  | .statute s =>
      if Forfeit.Law.enact s b .delay then some (some ⟨.statute,s.minimum⟩) else none

def Attached (b : Bond) (m : Material) (v : Option Selected) : Prop :=
  match m with
  | .bare => v=none
  | .written a p =>
      samePaper a=true ∧ uniform a=true ∧ Valid a b .delay ∧ p=.yes ∧
      v=some ⟨.contract,a.tariff⟩
  | .statute s => s.subject=b ∧ Forfeit.Law.within s.cause .delay=true ∧
      v=some ⟨.statute,s.minimum⟩

theorem read_iff (b m v) : read b m=some v ↔ Attached b m v := by
  cases m <;> simp [read,Attached,Forfeit.Writing.effective,Forfeit.Law.enact,
    and_assoc,eq_comm (a:=v)]



def Capital (b : Case) : Prop :=
  b.payment.primary.b.basis=.agreement ∧ b.payment.secured=b.payment.primary.b ∧
  b.claim=⟨b.payment.primary.b.units,0,0,0,0⟩ ∧
  b.paid=⟨b.payment.paid.attributed,0,0,0,0⟩ ∧ Collateral.clause b .security=some true

instance (b : Case) : Decidable (Capital b) := by unfold Capital; infer_instance

structure Share where
  right : Result
  delay : Option Selected
  deriving DecidableEq

def acquire (b : Case) (m : Material) : Option Share :=
  if Capital b then
    (titleOf b).bind fun z => (read b.payment.primary.b m).map fun a => ⟨z,a⟩
  else none



def Shift (b : Case) (z : Result) : Prop :=
  let f := b.payment
  Papers.bound f b.claim b.paid=true ∧
  Exceptions.retains b.reading f.i .title b.clauses=some true ∧ Law f b.cut ∧
  z.held+f.paid.attributed=f.primary.b.units ∧
  z.successor={f.primary.b with creditor:=f.i.surety,units:=f.paid.attributed} ∧
  z.terms=f.primary.terms ∧ z.date=f.move.date

theorem shift_iff (b z) : titleOf b=some z ↔ Shift b z := by
  unfold titleOf Shift
  rw [Papers.convey_iff]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun h => ?_)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := h
  cases z
  simp only [made,Cession.count,basis,Nat.min_eq_right cap,Result.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨by omega,rfl,rfl,rfl⟩
  · rintro ⟨k,rfl,rfl,rfl⟩
    exact ⟨by omega,rfl,rfl,rfl⟩

def Acquired (b : Case) (m : Material) (s : Share) : Prop :=
  Capital b ∧ Shift b s.right ∧ Attached b.payment.primary.b m s.delay

theorem acquire_iff (b m s) : acquire b m=some s ↔ Acquired b m s := by
  cases s
  simp only [acquire,Acquired,←shift_iff,←read_iff]
  split
  · next h => simp [h,Option.bind_eq_some,Option.map_eq_some]
  · next h => simp [h]

theorem extent_of {b m s} (ok : acquire b m=some s) :
    s.right.successor.units=b.payment.paid.attributed ∧
    0<s.right.successor.units ∧ s.right.successor.units≤b.payment.paid.delivery.what.units ∧
    s.right.held+s.right.successor.units=b.payment.primary.b.units ∧
    (s.right.held=0 ↔ b.payment.paid.attributed=b.payment.primary.b.units) := by
  obtain ⟨_,⟨_,_,h,sum,eq,_⟩,_⟩ := (acquire_iff ..).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,le⟩,_⟩ := h
  rw [eq]
  exact ⟨rfl,pos,le,sum,by omega⟩


def benefit (b : Case) (a : Offer) (p : Evidence) : Option Comparison.Benefit :=
  (fun s : Share => Comparison.Benefit.mk s.right.successor a.tariff) <$> acquire b (.written a p)

theorem benefit_iff (b a p u) : benefit b a p=some u ↔
    Capital b ∧ Papers.bound b.payment b.claim b.paid=true ∧
    Exceptions.retains b.reading b.payment.i .title b.clauses=some true ∧ Law b.payment b.cut ∧
    samePaper a=true ∧ uniform a=true ∧ Valid a b.payment.primary.b .delay ∧ p=.yes ∧
    u=⟨(made b.payment).successor,a.tariff⟩ := by
  simp only [benefit,Option.map_eq_some,acquire_iff,Acquired,Attached,←shift_iff,
    titleOf,Papers.convey_iff]
  constructor
  · rintro ⟨s,⟨c,⟨r,k,l,e⟩,d,f,g,j,_⟩,rfl⟩
    exact ⟨c,r,k,l,d,f,g,j,by rw [e]⟩
  · rintro ⟨c,r,k,l,d,f,g,j,rfl⟩
    exact ⟨⟨_,some ⟨.contract,a.tariff⟩⟩,⟨c,⟨r,k,l,rfl⟩,d,f,g,j,rfl⟩,rfl⟩

def legacy (b : Case) (a : Offer) (p : Evidence) :=
  Comparison.inherited b.reading b.payment b.claim b.paid b.clauses b.cut a p

theorem legacy_iff (b a p u) (c : Capital b) (w : uniform a=true) :
    legacy b a p=some u ↔
    benefit b a p=some u ∧ b.payment.paid.attributed=b.payment.primary.b.units := by
  rw [legacy,Comparison.inherited_iff,benefit_iff]
  constructor
  · rintro ⟨⟨r,k,l⟩,n,d,g,j,e⟩
    exact ⟨⟨c,r,k,l,d,w,g,j,e⟩,n⟩
  · rintro ⟨⟨_,r,k,l,d,_,g,j,e⟩,n⟩
    exact ⟨⟨r,k,l⟩,n,d,g,j,e⟩

theorem partial_gap {b a p u} (ok : benefit b a p=some u)
    (lt : b.payment.paid.attributed<b.payment.primary.b.units) :
    legacy b a p=none ∧ u.right.units=b.payment.paid.attributed ∧ u.tariff=a.tariff := by
  obtain ⟨c,_,_,l,_,w,_,_,rfl⟩ := (benefit_iff ..).mp ok
  refine ⟨?_,(extent _ _ _ ((title ..).mpr ⟨l,rfl⟩)).2.2.2.2.2.2.1,rfl⟩
  cases h : legacy b a p with
  | none => rfl
  | some v => exact (Nat.ne_of_lt lt ((legacy_iff b a p v c w).mp h).2).elim



theorem parallel {b m s} (ok : acquire b m=some s) (id : Key) (fresh : id≠b.payment.i.id) :
    let f := b.payment
    ((Cession.change f.primary (Comparison.bargain f id true true) b.cut true).map
        Comparison.effect).bind (fun z =>
          (read f.primary.b m).map (fun a => Share.mk z a))=some s ∧
    (Comparison.bargain f id true true).cause≠basis f ∧
    Cession.change f.primary (Comparison.bargain f id false true) b.cut true=none := by
  obtain ⟨_,sh,att⟩ := (acquire_iff ..).mp ok
  have h := (title ..).mpr ((Papers.convey_iff ..).mp ((shift_iff ..).mpr sh)).2.2
  have d := Comparison.differentGround _ _ _ id h fresh
  dsimp only
  rw [Comparison.equivalent _ _ _ h,(read_iff ..).mpr att]
  exact ⟨rfl,d.1,d.2.2⟩



structure Wire where
  cover : Promise.Cover
  debt : Promise.DebtBalance
  terms : Replacement.Attributes
  demand : Moment
  cut : Moment
  receipt : Item Delivery

def check (h : Wire) :=
  if h.debt.component=.principal ∧ Single.ordered h.debt h.terms h.receipt h.cut=true then
    Routes.Tape.go h.cover h.debt h.demand h.cut [Single.post h.receipt]
  else none

def book (h : Wire) (w : Routes.Tape.Balance) : Case :=
  let f := Single.fund h.cover h.debt h.terms h.receipt w
  ⟨.literal,f,⟨h.debt.due,0,0,0,0⟩,⟨f.paid.attributed,0,0,0,0⟩,[],h.cut⟩

def fromWire (h : Wire) (m : Material) :=
  (check h).bind fun w => (acquire (book h w) m).map fun s => (w,s)

theorem check_iff (h w) : check h=some w ↔
    h.debt.component=.principal ∧ Single.ordered h.debt h.terms h.receipt h.cut=true ∧
    Routes.Tape.go h.cover h.debt h.demand h.cut [Single.post h.receipt]=some w := by
  unfold check
  split
  · next h => simp [h.1,h.2]
  · next h => simp [←and_assoc,h]

theorem wire_iff (h m w s) : fromWire h m=some (w,s) ↔
    h.debt.component=.principal ∧
    Single.process h.cover h.debt h.terms h.demand h.cut h.receipt=some (w,s.right) ∧
    Capital (book h w) ∧ Papers.bound (book h w).payment (book h w).claim (book h w).paid=true ∧
    Attached (book h w).payment.primary.b m s.delay := by
  have gate : fromWire h m=some (w,s) ↔ check h=some w ∧ acquire (book h w) m=some s := by
    simp [fromWire,Option.bind_eq_some]
  rw [gate,check_iff,acquire_iff,Acquired,←shift_iff,titleOf,Papers.convey_iff,
    Single.trace,←together,title]
  constructor
  · rintro ⟨⟨d,t,g⟩,c,⟨l,_,p,e⟩,a⟩
    exact ⟨d,⟨t,g,p,e⟩,c,l,a⟩
  · rintro ⟨d,⟨t,g,p,e⟩,c,l,a⟩
    exact ⟨⟨d,t,g⟩,c,⟨l,rfl,p,e⟩,a⟩

theorem actual {h m w s} (ok : fromWire h m=some (w,s)) :
    s.right.successor.units=min
      (Promise.amount (Promise.prepare h.cover h.debt h.demand) h.debt.due) h.receipt.what.units ∧
    s.right.successor.units+w.excessP=h.receipt.what.units ∧ s.right.held=w.debt.face ∧
    s.right.held+s.right.successor.units=h.debt.due ∧
    Single.original (book h w).payment.paid=h.receipt := by
  have e := ((wire_iff ..).mp ok).2.1
  obtain ⟨_,_,_,_,_,q,r,k,_⟩ := Single.credited _ _ _ _ _ _ _ _ e
  exact ⟨Single.proceeds _ _ _ _ _ _ _ _ e,q,r,k,rfl⟩



structure Position where
  amount : Nat
  claim : Key × Option Key × Option Key
  ground : Ground
  delay : Option Selected
  start : Nat
  deriving DecidableEq

def position (v : Construction) (s : Share) (fresh first : Nat) : Position :=
  ⟨s.right.successor.units,identity v s.right fresh,
    if v=.law then s.right.successor.basis else .recourse,
    if v=.law then s.delay else none,origin v s.right first⟩

theorem contrast {b m s} (ok : acquire b m=some s) (fresh first : Nat)
    (newKey : fresh≠b.payment.primary.b.key) :
    let f := b.payment
    position .law s fresh first=⟨f.paid.attributed,
      (f.primary.b.key,f.primary.terms.security,f.primary.terms.interestTerms),
      .agreement,s.delay,first⟩ ∧
    position .substitute s fresh first=⟨f.paid.attributed,
      (fresh,none,none),.recourse,none,f.move.date.day⟩ ∧
    (position .law s fresh first).claim≠(position .substitute s fresh first).claim := by
  obtain ⟨c,⟨_,_,_,_,e,r,d⟩,_⟩ := (acquire_iff ..).mp ok
  simp [position,identity,origin,e,r,d,c.1,Ne.symm newKey]

end Dogma.Personal.Transfer.HistoryBenefits
