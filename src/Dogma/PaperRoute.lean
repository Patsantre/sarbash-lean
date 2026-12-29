import Dogma.DocumentPortionDuty
import Dogma.LaterPapersLoss



set_option autoImplicit false
namespace Dogma.Personal.PaperRoute
open Transfer Transfer.SuretyOutcome
open Papers.Listing (Sheet Viewpoint required)
open Papers.Listing.Bundle (Packet delivered)
open LaterPapers (Way)

structure Pair where
  cover : Cover
  first : DocumentPortion.Tender
  second : Joint
  complete : Evidence

def Pair.entry (x : Pair) : DocumentPortion.Input :=
  ⟨x.cover,x.second,none,[x.first],x.complete⟩

structure Title where
  prior : Cession.Receipt
  last : Result
  deriving DecidableEq, Repr

def Title.units (z : Title) := z.prior.attributed + z.last.successor.units

def acquire (x : Pair) : Option Title := do
  let ([r],z) ← DocumentPortion.transfer x.entry | none
  return ⟨r,z⟩

def Acquired (x : Pair) (z : Title) :=
  DocumentPortion.Established x.entry [z.prior] z.last

theorem acquire_iff (x z) : acquire x = some z ↔ Acquired x z := by
  cases z with
  | mk r t =>
    simp only [Acquired,← DocumentPortion.transfer_iff,acquire,bind,Option.bind_eq_some]
    constructor
    · rintro ⟨⟨rs,y⟩,h,g⟩
      cases rs with
      | nil => contradiction
      | cons a xs =>
        cases xs with
        | nil => cases g; exact h
        | cons => contradiction
    · exact fun h => ⟨_,h,rfl⟩


theorem transfer (x : Pair) :
    (acquire x).map (fun z => ([z.prior],z.last)) = DocumentPortion.transfer x.entry := by
  cases h : DocumentPortion.transfer x.entry with
  | none => simp [acquire,h]
  | some r =>
    obtain ⟨rs,z⟩ := r
    have k := DocumentPortion.receipts ((DocumentPortion.transfer_iff ..).mp h).1
    change rs.map DocumentPortion.original = [x.first] at k
    cases rs with
    | nil => contradiction
    | cons p ps =>
      cases ps with
      | nil => simp [acquire,h]
      | cons => simp at k

theorem firstApplied (x z) (h : acquire x = some z) :
    z.prior.delivery = x.first.cash ∧ z.prior.basis = x.cover.i.id ∧
    0 < z.prior.attributed ∧ z.prior.attributed ≤ x.first.cash.what.units ∧
    DocumentPortion.target z.prior.delivery = DocumentPortion.address x.cover.original ∧
    z.prior.delivery.what.giver = x.cover.i.surety ∧
    z.prior.delivery.what.recipient = x.cover.i.creditor ∧
    DocumentPortion.moved x.cover [z.prior] = z.prior.attributed := by
  obtain ⟨⟨_,steps⟩,_⟩ := (acquire_iff ..).mp h
  have entry : DocumentPortion.Entry x.entry [] x.first z.prior := by
    cases steps with
    | cons e tail => cases tail; exact e
  obtain ⟨id,pos,le,c,a,sel,key,d,g,r,moved,_⟩ := DocumentPortion.charged entry
  have payment : z.prior.delivery = x.first.cash := congrArg DocumentPortion.Tender.cash id
  have same : c = x.cover := by
    unfold DocumentPortion.line at sel
    split at sel
    · cases sel; rfl
    · contradiction
  subst c
  change DocumentPortion.moved x.cover [z.prior] = 0 + z.prior.attributed at moved
  exact ⟨payment,key,pos,le,d,g,r,by omega⟩



theorem sums (x z) (h : acquire x = some z) :
    z.prior.delivery = x.first.cash ∧ z.prior.basis = x.cover.i.id ∧
    z.prior.delivery.uid ≠ x.second.actual.uid ∧
    z.prior.delivery.time.earlier x.second.actual.time = true ∧
    0 < z.prior.attributed ∧ z.prior.attributed ≤ x.first.cash.what.units ∧
    0 < z.last.successor.units ∧ z.last.successor.units ≤ x.second.actual.what.units ∧
    z.last.date = x.second.actual.time ∧
    z.last.held + z.units + DocumentPortion.direct x.cover x.second = x.cover.original.units := by
  obtain ⟨⟨check,_⟩,part⟩ := (acquire_iff ..).mp h
  obtain ⟨payment,key,pos,le,_,_,_,moved⟩ := firstApplied _ _ h
  obtain ⟨when,uid,_⟩ := check.2.2.2.2 x.first.cash (List.mem_cons_self ..)
  obtain ⟨_,date,_,pos',_,applied,sum,_⟩ := DocumentPortion.amounts part
  refine ⟨payment,key,by rw [payment]; exact uid,by rw [payment]; exact when,
    pos,le,pos',applied.2.2.1,date,?_⟩
  change z.last.held + z.last.successor.units + DocumentPortion.moved x.cover [z.prior] +
      DocumentPortion.direct x.cover x.second = x.cover.original.units at sum
  unfold Title.units
  omega

theorem sameDebt (x z) (h : acquire x = some z) :
    DocumentPortion.target z.prior.delivery = DocumentPortion.address x.cover.original ∧
    DocumentPortion.target x.second.actual = DocumentPortion.address x.cover.original ∧
    z.prior.delivery.what.giver = x.cover.i.surety ∧
    x.second.actual.what.giver = x.cover.i.surety ∧
    z.prior.delivery.what.recipient = x.cover.i.creditor ∧
    x.second.actual.what.recipient = x.cover.i.creditor ∧
    z.last.successor = {x.cover.original with creditor := x.cover.i.surety,units := z.last.successor.units} := by
  have part := ((acquire_iff ..).mp h).2
  obtain ⟨_,_,_,_,d,g,r,_⟩ := firstApplied _ _ h
  obtain ⟨d',g',r',_,cr,_⟩ := DocumentPortion.parties part
  obtain ⟨orig,_,_,_,n,_⟩ := DocumentPortion.amounts part
  exact ⟨d,d',g,g',r,r'.trans cr,by rw [n]; exact orig⟩


theorem strictlyLarger (x z) (h : acquire x = some z) :
    z.prior.attributed < z.units ∧ z.last.successor.units < z.units := by
  obtain ⟨_,_,_,_,p,_,q,_⟩ := sums x z h
  unfold Title.units
  omega

structure Agreement where
  pact : Papers.Listing.Delay.Pact
  first : Way
  also : List Way
  deriving DecidableEq, Repr




structure Parcel where
  act : DocumentPortion.Act
  earlierReceipt : Key
  extent : Nat
  way : Way
  ruined : List Key
  deriving DecidableEq, Repr

def Parcel.packet (e : Parcel) := e.act.packet

structure File where
  funds : Pair
  view : Viewpoint
  inventory : Papers.Listing.File
  events : List Parcel
  recorded : Evidence
  ordinary : Moment
  agreement : Option Agreement

def acts (x : File) : DocumentPortion.Acts := ⟨x.events.map Parcel.act,x.recorded⟩
def limit (x : File) := (x.agreement.map fun a => a.pact.limit).getD x.ordinary
def fine (x : File) := x.agreement.bind fun a => a.pact.fixed



def context (x : File) (z : Title) : LaterPapers.Input :=
  ⟨DocumentPortion.current x.funds.cover x.funds.second [z.prior],x.view,x.inventory,
    [],x.recorded,x.ordinary,x.agreement.map fun a => ⟨a.pact,none⟩⟩

def ready (x : File) (z : Title) (t : Moment) :=
  OriginalReceipt.rule x.funds.cover == some true &&
  DocumentPortion.check x.funds.entry x.view x.inventory (acts x) &&
  z.last.date.through t && t.through x.funds.second.cut && z.last.date.through x.ordinary &&
  match x.agreement with
  | none => true
  | some a => a.pact.agreed.through t && LaterPapers.fits (context x z) z.last a.pact

def Facts (x : File) (z : Title) (t : Moment) :=
  OriginalReceipt.Usual x.funds.cover .documents ∧
  DocumentPortion.Known x.funds.entry x.view x.inventory (acts x) ∧
  z.last.date.through t = true ∧ t.through x.funds.second.cut = true ∧
  z.last.date.through x.ordinary = true ∧
  ∀ a, x.agreement = some a → a.pact.agreed.through t = true ∧
    LaterPapers.Permitted (context x z) z.last a.pact

theorem ready_iff (x z t) : ready x z t = true ↔ Facts x z t := by
  cases g : x.agreement <;>
    simp [ready,Facts,g,OriginalReceipt.rule,OriginalReceipt.usual_iff,
      DocumentPortion.check_iff,LaterPapers.fits_iff,and_assoc]

def accepts (a : Option Agreement) (u : Moment) (w : Way) :=
  match a with
  | none => true
  | some p => u.earlier p.pact.agreed || decide (w ∈ p.first :: p.also)

def Method (a : Option Agreement) (u : Moment) (w : Way) :=
  ∀ p, a = some p → p.pact.agreed.through u = true → w = p.first ∨ w ∈ p.also

theorem accepts_iff (a u w) : accepts a u w = true ↔ Method a u w := by
  cases a with
  | none => simp [accepts,Method]
  | some p =>
    cases k : u.earlier p.pact.agreed <;>
      simp [accepts,Method,← LaterPapers.notBefore,k]


theorem twoWays (p : Papers.Listing.Delay.Pact) (u : Moment)
    (h : p.agreed.through u = true) (w : Way) :
    accepts (some ⟨p,.courier,[.registered]⟩) u w = true ↔
      w = .courier ∨ w = .registered := by
  simp [accepts_iff,Method,h]

def good (x : File) (z : Title) (t : Moment) (p : Sheet) (e : Parcel) :=
  e.packet.time.through t && e.packet.deal == x.funds.cover.original.deal &&
    e.act.key == x.funds.cover.original.key && e.earlierReceipt == z.prior.delivery.uid &&
    e.extent == z.units && decide (delivered x.funds.cover x.funds.second p e.packet) &&
    accepts x.agreement e.packet.time e.way && decide (p.id ∉ e.ruined)

def Handed (x : File) (z : Title) (t : Moment) (p : Sheet) :=
  ∃ e ∈ x.events, e.packet.time.through t = true ∧ e.packet.deal = x.funds.cover.original.deal ∧
    e.act.key = x.funds.cover.original.key ∧ e.earlierReceipt = z.prior.delivery.uid ∧
    e.extent = z.units ∧ delivered x.funds.cover x.funds.second p e.packet ∧
    Method x.agreement e.packet.time e.way ∧ p.id ∉ e.ruined

theorem handed_iff (x z t p) :
    x.events.any (good x z t p) = true ↔ Handed x z t p := by
  simp only [List.any_eq_true,good,Handed,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,accepts_iff,and_assoc]

def pending (x : File) (z : Title) (t : Moment) :=
  (required x.view x.inventory).filter fun p => !(x.events.any (good x z t p))

abbrev Needed (x : File) := OriginalReceipt.Needed x.view x.inventory

theorem pending_iff (x z t p) :
    p ∈ pending x z t ↔ Needed x p ∧ ¬ Handed x z t p := by
  simp only [pending,required,List.mem_filter,Needed,OriginalReceipt.Needed,
    Bool.not_eq_true',← Bool.not_eq_true,handed_iff]

def Remainder (x : File) (z : Title) (t : Moment) (ps : List Sheet) :=
  ∃ f : Sheet → Bool, (∀ p, f p = true ↔ ¬ Handed x z t p) ∧
    (required x.view x.inventory).filter f = ps

theorem remainder_iff (x z t ps) : pending x z t = ps ↔ Remainder x z t ps := by
  let f := fun p => !(x.events.any (good x z t p))
  have spec (p) : f p = true ↔ ¬ Handed x z t p := by
    rw [← handed_iff]
    dsimp only [f]
    cases x.events.any (good x z t p) <;> decide
  constructor
  · exact fun h => ⟨f,spec,h⟩
  · rintro ⟨g,s,h⟩
    have eq : g = f := funext fun p => Bool.eq_iff_iff.mpr ((s p).trans (spec p).symm)
    subst g
    exact h

def inspect (x : File) (t : Moment) :=
  (acquire x.funds).map fun z => (z, if ready x z t then some (pending x z t) else none)

theorem independent (x t) : (inspect x t).map Prod.fst = acquire x.funds := by
  cases h : acquire x.funds <;> simp [inspect,h]

theorem inspect_iff (x t z ps) :
    inspect x t = some (z,some ps) ↔ Acquired x.funds z ∧ Facts x z t ∧ Remainder x z t ps := by
  simp [inspect,Option.map_eq_some',← acquire_iff,← ready_iff,← remainder_iff]
  exact ⟨fun ⟨_,a,rfl,k⟩ => ⟨a,k⟩,fun ⟨a,k⟩ => ⟨_,a,rfl,k⟩⟩

theorem every (x t z) :
    inspect x t = some (z,some []) ↔ Acquired x.funds z ∧ Facts x z t ∧
      ∀ p, Needed x p → Handed x z t p := by
  have nil (ps : List Sheet) : ps = [] ↔ ∀ p, p ∉ ps := by
    cases ps with
    | nil => simp
    | cons p ps => exact iff_of_false (by intro h; cases h) (fun h => h p (List.mem_cons_self ..))
  rw [inspect_iff,← remainder_iff,nil]
  simp only [pending_iff,not_and,Classical.not_not]

theorem unsettled (x t z) :
    inspect x t = some (z,none) ↔ Acquired x.funds z ∧ ¬ Facts x z t := by
  simp [inspect,Option.map_eq_some',← acquire_iff,← ready_iff]
  exact ⟨fun ⟨_,a,rfl,k⟩ => ⟨a,k⟩,fun ⟨a,k⟩ => ⟨_,a,rfl,k⟩⟩


theorem face {x t z ps p} (h : inspect x t = some (z,some ps)) (m : p ∈ ps) :
    OriginalReceipt.Describes x.funds.cover p ∧
    p.debt.units = z.last.held + z.units + DocumentPortion.direct x.funds.cover x.funds.second ∧
    ¬ Handed x z t p := by
  obtain ⟨a,f,r⟩ := (inspect_iff ..).mp h
  rw [← (remainder_iff ..).mpr r,pending_iff] at m
  have desc := f.2.1.1.2.2.1 p m.1.1
  have total := (sums _ _ ((acquire_iff ..).mpr a)).2.2.2.2.2.2.2.2.2
  exact ⟨desc,by rw [desc.1,total]; rfl,m.2⟩

end Dogma.Personal.PaperRoute
