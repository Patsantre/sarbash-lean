import Dogma.ReplyPayment



set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement
open Triangle Means.Instant Means.Instant.Presentation
open Dogma.Personal.Transfer.SuretyOutcome (Cover left Same fund items one)
open Dogma.Personal.Transfer (Law made)

theorem availableAmount (x w p es r) (h : Admitted x w p es r) :
    0<p.x.demand.what.amount ∧ p.x.demand.what.amount≤r.booked.principalLeft ∧
    p.x.demand.what.amount≤p.x.file.relation.bound ∧
    (Prefix.opening p.x.file).credited+r.booked.principalLeft+r.booked.cash+r.booked.net=
      p.x.file.relation.debt.units ∧
    (Prefix.opening p.x.file).extra=0 := by
  obtain ⟨q,u,n,pay,amount⟩ := h
  have good := ((response ..).mp q).1
  have positive : 0<p.x.demand.what.amount := good.1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  obtain ⟨lim,sep⟩ := ceiling _ _ w good
  let b := current p.x
  let t := p.x.demand.time
  obtain ⟨_,eq⟩ := (available ..).mp u
  change opinion p.x.law b t (price w (matter p es)) p.x.branch=_ at eq
  cases j : Quota.account p.x.law.quota p.x.law.law b t p.x.branch.path <;>
    cases owns : p.x.branch.path.owns <;> simp [opinion,j,owns] at eq
  subst r
  rename_i s
  have safe := (Quota.safeAccount _ _ _ _ _ _ j sep).1
  have k := notSpent _ _ _ _ _ _ _ _ lim safe pay
  have w1 := Nat.sub_add_cancel safe
  obtain ⟨_,_,f,_,z⟩ := (Prefix.opening_iff p.x.file (Prefix.opening p.x.file)).mp rfl
  change n+Offset.Register.used s b.facts.principal.b.key ≤ (Prefix.opening p.x.file).openAmount ∧
    _ ∧ n≤p.x.file.relation.bound at k
  have m : Offset.Register.room s b.facts.principal + Offset.Register.used s b.facts.principal.b.key =
      (Prefix.opening p.x.file).openAmount := w1
  refine ⟨positive,?_,Nat.le_trans amount k.2.2,?_,?_⟩ <;>
    simp only [report,observed,Offset.Register.used] at * <;> omega

def effect (x : Start) (w : Clock) (p : Payment) (es : List Answer) :=
  (balance x w p es p.x.file.relation.debt.units).map (normal p)

theorem recourse (x w p es z) : effect x w p es=some (.recourse z) ↔
    Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
    ∃ f,balance x w p es p.x.file.relation.debt.units=some f ∧ 0<f.used ∧ z=title p f.used := by
  cases k : balance x w p es p.x.file.relation.debt.units with
  | none => simp [effect,k]
  | some f =>
    cases d : Warning.defaultRoute p.x.file.relation.basis <;>
      by_cases b : f.used=0 <;> simp [effect,k,normal,b,d,Nat.pos_iff_ne_zero,eq_comm]

def allocation (c : Cover) (p : Payment) (f : Flow) :=
  let b := fund c p.actual (left f)
  {b with paid:={b.paid with attributed:=f.used}}

def portions (f : Flow) : Personal.Papers.Parts := ⟨f.used,0,0,0,0⟩

def convey (c : Cover) (x : Start) (w : Clock) (p : Payment) (es : List Answer) := do
  let f ← balance x w p es p.x.file.relation.debt.units
  if Personal.Transfer.SuretyOutcome.valid c p && c.full==Evidence.yes && c.terms.due.through p.actual.time then
    Personal.Papers.convey c.reading (allocation c p f) (items (left f)) (portions f) c.rules p.cut
  else none

theorem passed (c x w p es z) : convey c x w p es=some z ↔
    ∃ f, balance x w p es p.x.file.relation.debt.units=some f ∧
    Same c p ∧ c.full=.yes ∧ c.terms.due.through p.actual.time=true ∧
    Personal.Papers.bound (allocation c p f) (items (left f)) (portions f)=true ∧
    Personal.Exceptions.retains c.reading c.i .title c.rules=some true ∧
    Law (allocation c p f) p.cut ∧ made (allocation c p f)=z := by
  have guard (b : Bool) (r : Option Personal.Transfer.Result) :
      (if b then r else none)=some z ↔ b=true ∧ r=some z := by cases b <;> simp
  simp only [convey,bind,Option.bind_eq_some,guard,Bool.and_eq_true,one,beq_iff_eq,
    Personal.Papers.convey_iff,and_assoc]
  rfl

theorem identity (c x w p es z) (h : convey c x w p es=some z) :
    effect x w p es=some (.security z.successor.units) ∧
    (∀ t,effect x w p es≠some (.recourse t)) ∧
    z.successor={c.original with creditor:=c.i.surety,units:=z.successor.units} ∧
    z.terms=c.terms ∧ z.date=p.actual.time ∧ 0<z.successor.units ∧
    ∃ f, balance x w p es p.x.file.relation.debt.units=some f ∧
      z.successor.units=f.used ∧ z.held=f.external ∧
      z.successor.units+f.extra=p.actual.what.units ∧
      min c.original.units (f.old+f.before)+z.successor.units+z.held=c.original.units := by
  obtain ⟨f,bal,⟨_,basis,orig,_⟩,_,_,_,_,law,make⟩ := (passed ..).mp h
  have move := (Personal.Transfer.title (allocation c p f) p.cut z).mpr ⟨law,make⟩
  have k := (Personal.Transfer.fixedInstrument _ _ _ move).2
  obtain ⟨_,_,_,_,u,d,s,sum,_⟩ := Personal.Transfer.extent _ _ _ move
  change z.successor.units=f.used at s
  change z.held+z.successor.units=left f at sum
  have pos : 0<f.used := law.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  obtain ⟨_,pr,_,paid,net,_⟩ := intact _ _ _ _ _ _ bal
  have precise : z.held=f.external := by unfold left at sum;omega
  have yes : effect x w p es=some (.security z.successor.units) := by
    simp [effect,bal,normal,basis,Warning.defaultRoute,s,Nat.ne_of_gt pos]
  refine ⟨yes,fun t => by rw [yes];simp,?_,u,d,by omega,f,bal,s,precise,by omega,?_⟩
  · rw [s];exact k
  · rw [←orig,s,precise];exact net
end Dogma.Secondary.Correspondence.Settlement
