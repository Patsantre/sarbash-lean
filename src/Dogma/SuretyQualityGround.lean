import Dogma.SuretyQualityFacts
import Dogma.Forfeit
import Dogma.LateAcceptance





set_option autoImplicit false

namespace Dogma.Personal.SuretyQuality
open RightBeforeSurety Promise Redress



structure Permission where
  debt : Bond
  kind : Flaw
  first : Moment
  last : Moment
  deriving DecidableEq, Repr

def excused (f : Input) (l : Lot) (a : List Permission) (k : Flaw) :=
  a.any fun p => p.debt == item f && p.kind == k && l.offer.act.time.inside p.first p.last

def Permitted (f : Input) (l : Lot) (a : List Permission) (k : Flaw) :=
  ∃ p∈a, p.debt=item f ∧ p.kind=k ∧ p.first.through l.offer.act.time=true ∧
    l.offer.act.time.through p.last=true

theorem excused_iff (f l a k) : excused f l a k=true ↔ Permitted f l a k := by
  simp [excused,Permitted,Moment.inside,List.any_eq_true,and_assoc]




def breach (f : Input) (l : Lot) (a : List Permission) (k : Flaw) :=
  observed f l k && !excused f l a k

def BreachAt (f : Input) (l : Lot) (a : List Permission) (k : Flaw) :=
  Linked f l ∧ born f=true ∧ l.offer.act.time.through f.cut=true ∧
  Deviation f l k ∧ ¬ Permitted f l a k

theorem breach_iff (f l a k) : breach f l a k=true ↔ BreachAt f l a k := by
  simp only [breach,BreachAt,Bool.and_eq_true,Bool.not_eq_true',observed_iff,
    ← excused_iff,Bool.not_eq_true,and_assoc]

theorem before_act (f l a k) (h : f.cut.earlier l.offer.act.time=true) :
    breach f l a k=false := by
  have notYet : l.offer.act.time.through f.cut=false := by
    rw [← Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at h
    omega
  simp [breach,observed,seen,notYet]




theorem across (f : Input) (l : Lot) (a : List Permission) (t : Moment)
    (h : Linked f l) (b : f.sale.record.terms.concluded.through t=true)
    (early : t.earlier l.offer.act.time=true) (p : 0 < pending l f.cut)
    (free : ¬ Permitted f l a .quality) :
    let g := {f with cut:=t}
    item g=item f ∧ openGoods g l=f.sale.quantity ∧ 0 < openGoods g l ∧
    breach g l a .quality=false ∧ 0 < openGoods f l ∧ breach f l a .quality=true := by
  let g := {f with cut:=t}
  have past := (pending_iff ..).mp p
  obtain ⟨vis,received,u,m,u0⟩ := past
  have birth : born f=true := by
    unfold born
    simp only [Moment.through_iff,Moment.before_iff] at early b vis ⊢
    omega
  have zero : taken l g.cut=false := by
    have z : l.offer.act.time.through t=false := by
      rw [← Bool.not_eq_true,Moment.through_iff]
      rw [Moment.before_iff] at early
      omega
    simp [taken,seen,g,z]
  have all : openGoods g l=f.sale.quantity := by
    have bg : born g=true := b
    simp only [openGoods,bg,if_true,receivedUnits,pending,zero,Bool.false_eq_true,
      if_false,Nat.sub_zero,Nat.add_zero]
  have pos : 0 < openGoods f l := by rw [openGoods,if_pos birth]; omega
  have large := conservation f l h birth
  refine ⟨rfl,all,all.symm ▸ (show 0 < f.sale.quantity from by omega),
    before_act g l a _ early,pos,(breach_iff ..).mpr ?_⟩
  exact ⟨h,birth,vis,⟨u,m,u0.1⟩,free⟩





inductive ProofOfCare where
  | negligence | diligent | unresolved
  deriving DecidableEq, Repr

structure Clause where
  debt : Bond
  form : Obligations.Penalty.Writing
  starts : Moment
  stops : Option Moment
  causes : List Flaw
  amount : Nat
  paidAt : Option (Moment × Nat) := none
  deriving DecidableEq

structure Episode where
  permissions : List Permission
  proof : ProofOfCare
  clause : Clause
  deriving DecidableEq

def coveredBreach (f : Input) (l : Lot) (e : Episode) :=
  e.clause.causes.any (breach f l e.permissions)

theorem covered_iff (f l e) :
    coveredBreach f l e=true ↔ ∃ k∈e.clause.causes, BreachAt f l e.permissions k := by
  simp [coveredBreach,List.any_eq_true,breach_iff]




def file (f : Input) (l : Lot) (e : Episode) : Fault.File :=
  let t := l.offer.act.time
  let care : Fault.Finding := ⟨t,if e.proof==.diligent then .yes else .unknown⟩
  { facts:=⟨false,false,none,.unrelated,.general⟩
    breach:=⟨item f,t,if coveredBreach f l e then .defective else .none⟩
    wrongful:=⟨t,if coveredBreach f l e then .yes else .no⟩
    grade:=if e.proof==.negligence then some (t,.simple) else none
    review:=⟨care,care⟩
    events:=[]
    close:=none }

def charge (f : Input) (e : Episode) : Forfeit.Title :=
  ⟨e.clause.debt,.any,e.clause.starts,e.clause.stops,.money f.sale.record.terms.currency,
    ⟨.contract,⟨e.clause.amount,0,none⟩⟩⟩

def assessed (f : Input) (l : Lot) (e : Episode) :=
  Forfeit.status .business .text (charge f e) ⟨file f l e,0,deviates f l .late⟩ f.cut

theorem culpable (f l e) (h : coveredBreach f l e=true)
    (vis : l.offer.act.time.through f.cut=true) :
    Fault.liable (Fault.resolve .business .text (file f l e) f.cut)=.yes ↔
      e.proof=.negligence := by
  obtain ⟨_,_,z⟩ := (covered_iff ..).mp h
  have ne : (item f).debtor ≠ (item f).creditor := by
    obtain ⟨base,_⟩ := z.1
    have distinct := base.1
    simp only [Plea.Bargain.skeleton,Sale.InScope] at base
    unfold Origin.Agreed at distinct
    simp only [Plea.Bargain.skeleton] at distinct
    change f.sale.record.terms.seller ≠ f.sale.record.terms.buyer
    rw [← base.2.1,← base.2.2.1]
    exact distinct.1
  have same : l.offer.act.time.through l.offer.act.time=true := by simp [Moment.through]
  have before : l.offer.act.time.earlier l.offer.act.time=false := by simp [Moment.earlier]
  cases g : e.proof <;>
    simp [Fault.resolve,file,h,vis,Fault.invalidRecord,Fault.attributed,ne,same,before,
      Fault.aliases,Fault.obstacleRows,Fault.record,Fault.visible,Fault.degree,Fault.care,
      Fault.standard,Fault.storage,Fault.locked,Fault.responsibility,Fault.liable,
      g,Option.any,Option.filter]

theorem assessed_iff (f l e) : assessed f l e=.yes ↔
    e.clause.debt=item f ∧ e.clause.starts.through l.offer.act.time=true ∧
    (∀ t, e.clause.stops=some t → l.offer.act.time.earlier t=true) ∧
    (∃ k∈e.clause.causes, BreachAt f l e.permissions k) ∧ e.proof=.negligence := by
  rw [assessed,Forfeit.right]
  have cov : Forfeit.Covered (charge f e) ⟨file f l e,0,deviates f l .late⟩ f.cut ↔
      e.clause.debt=item f ∧ e.clause.starts.through l.offer.act.time=true ∧
      l.offer.act.time.through f.cut=true ∧
      (∀ t, e.clause.stops=some t → l.offer.act.time.earlier t=true) ∧
      coveredBreach f l e=true := by
    cases h : coveredBreach f l e <;>
      simp [Forfeit.Covered,charge,file,Forfeit.Kind,Moment.inside,h,and_assoc]
  rw [cov,← covered_iff]
  constructor
  · rintro ⟨⟨b,s,t,d,h⟩,g⟩
    exact ⟨b,s,d,h,(culpable f l e h t).mp g⟩
  rintro ⟨b,s,d,h,g⟩
  obtain ⟨_,_,x⟩ := (covered_iff ..).mp h
  exact ⟨⟨b,s,x.2.2.1,d,h⟩,(culpable f l e h x.2.2.1).mpr g⟩

def originalFile (f : Input) : Personal.File :=
  ⟨item f,f.sale.record.terms.concluded,none⟩



def includesFine (f : Input) (c : Cover) (t : Moment) :=
  let i := c.guaranty
  (match i.check with | .ok _ => true | _ => false) &&
  decide (separate f c) && i.selects (item f).key (item f).debtor (item f).creditor &&
  included i c.words c.catalogue c.agreements c.signed (originalFile f) &&
  c.signed.through t && decide (i.effectiveFrom ≤ t.day) &&
  i.activeOn t.day && i.covers .penalty

def ScopeAt (f : Input) (c : Cover) (t : Moment) :=
  let i := c.guaranty
  Founded i ∧ separate f c ∧
  (item f).debtor=i.debtor ∧ (item f).creditor=i.creditor ∧
  (i.scope=.specified (item f).key ∨ i.scope=.allExistingAndFuture) ∧
  included i c.words c.catalogue c.agreements c.signed (originalFile f)=true ∧
  c.signed.through t=true ∧ i.effectiveFrom ≤ t.day ∧ i.activeOn t.day=true ∧
  i.covers .penalty=true

theorem scope_iff (f c t) : includesFine f c t=true ↔ ScopeAt f c t := by
  simp only [includesFine,ScopeAt,Bool.and_eq_true,decide_eq_true_eq,selected,← founded,and_assoc]
  cases c.guaranty.check with
  | error => simp
  | ok u => cases u; simp

def secured (f : Input) (l : Lot) (c : Cover) :=
  linked f l && decide (0 < openGoods f l) && includesFine f c f.cut

theorem secured_iff (f l c) : secured f l c=true ↔
    Linked f l ∧ born f=true ∧
    (receivedUnits l f.cut < f.sale.quantity ∨
      (taken l f.cut=true ∧ ∃ u∈l.units, Unfixed l f.cut u)) ∧ ScopeAt f c f.cut := by
  simp [secured,linked_iff,interest_iff,scope_iff,and_assoc]

def paidFine (e : Episode) (t : Moment) :=
  match e.clause.paidAt with
  | none => 0
  | some (d,p) => if d.through t then p else 0




def callable (f : Input) (l : Lot) (e : Episode) (n : Nat) :=
  l.offer.received && (limit f l).earlier f.cut &&
  e.clause.form != .oral && assessed f l e == .yes &&
  e.clause.paidAt.all (fun p => l.offer.act.time.through p.1 &&
    p.1.through f.sale.record.atTime && decide (p.2 ≤ e.clause.amount)) &&
  decide (0<n ∧ n ≤ e.clause.amount - paidFine e f.cut)

def FineDue (f : Input) (l : Lot) (e : Episode) (n : Nat) :=
  l.offer.received=true ∧ (limit f l).earlier f.cut=true ∧
  e.clause.form ≠ .oral ∧ e.clause.debt=item f ∧
  e.clause.starts.through l.offer.act.time=true ∧
  (∀ t, e.clause.stops=some t → l.offer.act.time.earlier t=true) ∧
  (∃ k∈e.clause.causes, BreachAt f l e.permissions k) ∧ e.proof=.negligence ∧
  (∀ p, e.clause.paidAt=some p → l.offer.act.time.through p.1=true ∧
    p.1.through f.sale.record.atTime=true ∧ p.2 ≤ e.clause.amount) ∧
  0<n ∧ paidFine e f.cut+n ≤ e.clause.amount

theorem callable_iff (f l e n) : callable f l e n=true ↔ FineDue f l e n := by
  have fits : (0<n ∧ n ≤ e.clause.amount - paidFine e f.cut) ↔
      0<n ∧ paidFine e f.cut+n ≤ e.clause.amount := by omega
  cases h : e.clause.paidAt <;>
    simp [callable,FineDue,assessed_iff,Option.all,h,fits,and_assoc]



def slice (f : Input) (l : Lot) (n : Nat) : DebtBalance :=
  ⟨{originalFile f with defaultAt:=some l.offer.act.time},item f,
    f.sale.record.terms.currency,n,.penalty⟩

def request (f : Input) (c : Cover) (n : Nat) : Suit :=
  ⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,(item f).key,
    .money f.sale.record.terms.currency,n⟩

theorem within (f l c n) (h : Linked f l) (v : seen l f.cut=true)
    (sep : separate f c) :
    Within c (slice f l n) f.cut ↔ ScopeAt f c f.cut := by
  have inc : included c.guaranty c.words c.catalogue c.agreements c.signed (slice f l n).file =
      included c.guaranty c.words c.catalogue c.agreements c.signed (originalFile f) := by
    cases c.words <;> rfl
  have date : f.sale.record.terms.concluded.through l.offer.act.time=true := by
    obtain ⟨_,_,_,_,_,_,lt,_⟩ := h
    simp [Moment.through,lt]
  rw [Within,inc]
  constructor
  · rintro ⟨a,b,d,_,i,_,j,k,_,m,o,r⟩
    exact ⟨a,sep,m,o,r,b,d,i,j,k⟩
  rintro ⟨a,_,m,o,r,b,d,i,j,k⟩
  exact ⟨a,b,d,⟨l.offer.act.time,rfl,date,v⟩,i,rfl,j,k,by simp [Basis,slice],m,o,r⟩

def fineClaim (f : Input) (l : Lot) (e : Episode) (c : Cover) (n : Nat) :=
  if callable f l e n && includesFine f c l.offer.act.time then
    (recover c (slice f l n) f.cut).filter (fun q => q.qty==n)
  else none

theorem fine_iff (f l e c n q) : fineClaim f l e c n=some q ↔
    FineDue f l e n ∧ ScopeAt f c l.offer.act.time ∧ ScopeAt f c f.cut ∧
    Room c n ∧ q=request f c n := by
  have exactPart (r : Option Suit) : r.filter (fun x => x.qty==n)=some q ↔
      r=some q ∧ q.qty=n := by
    cases r with
    | none => simp [Option.filter]
    | some a =>
      by_cases p : a.qty=n <;> simp [Option.filter,p] <;> exact fun h => h ▸ p
  have gate : (callable f l e n && includesFine f c l.offer.act.time)=true ↔
      FineDue f l e n ∧ ScopeAt f c l.offer.act.time := by
    rw [Bool.and_eq_true,callable_iff,scope_iff]
  unfold fineClaim
  split
  · next g =>
    obtain ⟨due,scope⟩ := gate.mp g
    have fields := due
    obtain ⟨_,_,_,_,_,_,⟨_,_,b⟩,_,_,pos,_⟩ := fields
    have doc := within f l c n b.1 b.2.2.1 scope.2.1
    rw [exactPart,recover_iff,doc,show (slice f l n).due=n from rfl]
    constructor
    · rintro ⟨⟨w,_,rfl⟩,max⟩
      change amount (prepare c (slice f l n) f.cut) n=n at max
      exact ⟨due,scope,w,(room_iff c (slice f l n) f.cut n pos).mp max,by rw [max]; rfl⟩
    · rintro ⟨_,_,w,r,rfl⟩
      rw [(room_iff c (slice f l n) f.cut n pos).mpr r]
      exact ⟨⟨w,pos,rfl⟩,rfl⟩
  · next no =>
    exact iff_of_false (by simp) fun x => no (gate.mpr ⟨x.1,x.2.1⟩)

theorem money_only (f l e c n q) (h : fineClaim f l e c n=some q) :
    q.asset=.money f.sale.record.terms.currency ∧ q.qty=n ∧
    q.principal=(item f).key ∧ q.k=(item f).creditor ∧ q.p=c.guaranty.surety ∧
    q.p ≠ (item f).debtor ∧ q.p ≠ q.k := by
  obtain ⟨_,_,w,_,rfl⟩ := (fine_iff ..).mp h
  exact ⟨rfl,rfl,rfl,w.2.2.2.1.symm,rfl,
    by rw [w.2.2.1]; exact Ne.symm w.1.1,Ne.symm w.1.2.1⟩


theorem no_ground (f l e c n)
    (no : ∀ k∈e.clause.causes, ¬ BreachAt f l e.permissions k) :
    fineClaim f l e c n=none := by
  cases a : fineClaim f l e c n with
  | none => rfl
  | some q =>
    obtain ⟨⟨_,_,_,_,_,_,⟨k,m,b⟩,_⟩,_⟩ := (fine_iff ..).mp a
    exact (no k m b).elim




theorem continuity (f l e c t)
    (h : Linked f l) (b : f.sale.record.terms.concluded.through t=true)
    (early : t.earlier l.offer.act.time=true) (p : 0 < pending l f.cut)
    (free : ¬ Permitted f l e.permissions .quality)
    (left : ScopeAt f c t) (right : ScopeAt f c f.cut) :
    let g := {f with cut:=t}
    item g=item f ∧ secured g l c=true ∧ secured f l c=true ∧
    (∀ n, fineClaim g l e c n=none) ∧ breach f l e.permissions .quality=true ∧
    (∀ n q, fineClaim f l e c n=some q ↔ FineDue f l e n ∧
      ScopeAt f c l.offer.act.time ∧ Room c n ∧ q=request f c n) := by
  let g := {f with cut:=t}
  obtain ⟨same,_,positive,_,after,k⟩ := across f l e.permissions t h b early p free
  have other : Linked g l := by
    obtain ⟨a,j,w,d,y,_,u,z,r,x,v,i,s,m,o⟩ := h
    have reach : t.through f.sale.record.atTime=true := by
      simp only [Moment.through_iff,Moment.before_iff] at z early ⊢
      omega
    exact ⟨a,j,w,d,y,reach,u,z,r,x,v,i,s,m,o⟩
  refine ⟨same,?_,?_,?_,k,?_⟩
  · exact (Bool.and_eq_true ..).mpr
      ⟨(Bool.and_eq_true ..).mpr ⟨(linked_iff ..).mpr other,decide_eq_true positive⟩,
        (scope_iff g c t).mpr left⟩
  · exact (Bool.and_eq_true ..).mpr
      ⟨(Bool.and_eq_true ..).mpr ⟨(linked_iff ..).mpr h,decide_eq_true after⟩,
        (scope_iff ..).mpr right⟩
  · intro n
    apply no_ground
    intro j _ hj
    have a := (breach_iff ..).mpr hj
    rw [before_act g l e.permissions j early] at a
    contradiction
  · intro n q
    simp only [fine_iff,right,true_and]






structure Closing where
  decision : Item Accepted.Decision
  awards : List (Item Accepted.Sum)
  deriving DecidableEq, Repr

def recordOf (f : Input) (l : Lot) (x : Closing) : Accepted.File :=
  ⟨terms f l,l.offer,deviates f l .quality,x.decision,x.awards,false⟩

def ledger (x : Closing) :=
  (x.awards.filter (fun a => a.what.name == .penalty)).map
    (fun a => (a.time,a.what.paid,a.what.fullAmount))

def expected (e : Episode) :=
  e.clause.paidAt.toList.map (fun p => (p.1,p.2,e.clause.amount))

def keys (f : Input) (x : Closing) :=
  f.sale.record.terms.origin :: x.decision.uid :: (x.awards.map Item.uid ++ (tape f).map Item.uid)

def consistent (f : Input) (l : Lot) (e : Episode) (x : Closing) :=
  linked f l && EventKeys.distinct (keys f x) &&
  l.units.all (fun u => u.afterWork.all (fun (w : Retest) => f.cut.earlier w.atTime)) &&
  x.awards.all (Accepted.relevant (recordOf f l x) f.cut) && ledger x == expected e

def Consistent (f : Input) (l : Lot) (e : Episode) (x : Closing) :=
  Linked f l ∧ EventKeys.Unique (keys f x) ∧
  (∀ u∈l.units, ∀ w, u.afterWork=some w → f.cut.earlier w.atTime=true) ∧
  (∀ a∈x.awards, Accepted.relevant (recordOf f l x) f.cut a=true) ∧ ledger x=expected e

theorem consistent_iff (f l e x) : consistent f l e x=true ↔ Consistent f l e x := by
  have later (u : UnitTest) :
      u.afterWork.all (fun (w : Retest) => f.cut.earlier w.atTime)=true ↔
        ∀ w, u.afterWork=some w → f.cut.earlier w.atTime=true := by
    cases u.afterWork <;> simp [Option.all]
  simp [consistent,Consistent,linked_iff,EventKeys.distinct_iff,List.all_eq_true,later,and_assoc]

def joint (f : Input) (l : Lot) (e : Episode) (c : Cover) (x : Closing)
    (v : Accepted.View) (n : Nat) :=
  if consistent f l e x then
    (Accepted.answers v (recordOf f l x) f.cut).map fun z => (z,fineClaim f l e c n)
  else []



theorem joint_iff (f l e c x v n z r) : (z,r)∈joint f l e c x v n ↔
    Consistent f l e x ∧ Accepted.Lawful v (recordOf f l x) f.cut z ∧
    (∀ q, r=some q ↔ FineDue f l e n ∧ ScopeAt f c l.offer.act.time ∧
      ScopeAt f c f.cut ∧ Room c n ∧ q=request f c n) := by
  have eq : fineClaim f l e c n=r ↔ (∀ q, r=some q ↔ fineClaim f l e c n=some q) := by
    constructor
    · rintro rfl _; exact Iff.rfl
    intro a
    cases h : fineClaim f l e c n with
    | some q => exact ((a q).mpr h).symm
    | none =>
      cases u : r with
      | none => rfl
      | some q => exact h.symm.trans ((a q).mp u)
  simp only [← fine_iff,← eq,← Accepted.answer_iff,← consistent_iff,joint]
  cases consistent f l e x <;> simp [List.mem_map]
  exact ⟨fun ⟨_,m,p,u⟩ => ⟨p ▸ m,u⟩,fun h => ⟨z,h.1,rfl,h.2⟩⟩

end Dogma.Personal.SuretyQuality
