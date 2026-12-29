import Dogma.ActiveFrozenMail
import Dogma.DemandTime



set_option autoImplicit false
namespace Dogma.Plural.Active.Mail
open DemandTime (Clock)

structure Packet where
  notice : Item DemandTime.Call
  delivery : Evidence
  untilDate : Moment
  deriving DecidableEq, Repr

def relevant (a : FileAt) (c : Moment) (p : Packet) :=
  let e := p.notice
  e.deal==a.debt.file.deal && e.what.key==a.debt.file.key &&
    e.what.toWhom==debtor a && a.debt.file.group.holders.member e.what.byWhom &&
    e.time.through c

def debtRoute (a : FileAt) (p : Packet) :=
  a.debt.file.route (debtor a) p.notice.what.byWhom

def established (c : Moment) (p : Packet) :=
  match p.notice.what.received with
  | some _ => p.delivery==Evidence.yes
  | none => p.delivery==Evidence.no && c.through p.untilDate

def sound (v : Clock) (a : FileAt) (c : Moment) (p : Packet) :=
  DemandTime.directed (debtRoute a p) p.notice &&
    (v==.presentation || established c p)

theorem isRelevant (a c p) : relevant a c p=true ↔
    p.notice.deal=a.debt.file.deal ∧ p.notice.what.key=a.debt.file.key ∧
    p.notice.what.toWhom=debtor a ∧ p.notice.what.byWhom∈a.debt.file.group.holders.ids ∧
    p.notice.time.through c=true := by
  simp [relevant,Parties.member_iff,and_assoc]

theorem qualified (v a c p) : sound v a c p=true ↔
    DemandTime.Directed (debtRoute a p) p.notice ∧
    (v=.presentation ∨
    ((∃ t,p.notice.what.received=some t) ∧ p.delivery=.yes) ∨
    (p.notice.what.received=none ∧ p.delivery=.no ∧ c.through p.untilDate=true)) := by
  cases h : p.notice.what.received <;>
    simp [sound,DemandTime.directed_iff,established,h,and_assoc]

def letters (a : FileAt) (c : Moment) (xs : List Packet) := xs.filter (relevant a c)
def valid (v a c xs) :=
  (letters a c xs).all (sound v a c) &&
  Many.distinct ((letters a c xs).map (fun p => p.notice.uid))

def dated (p : Packet) (t : Moment) : Letter :=
  ⟨p.notice.uid,p.notice.deal,t,⟨p.notice.what.key,p.notice.what.byWhom,p.notice.what.toWhom⟩⟩

def view (v : Clock) (a : FileAt) (c : Moment) (xs : List Packet) :=
  (letters a c xs).bind fun p =>
    (DemandTime.stamp v p.notice).toList.map (dated p)

theorem projected (v a c xs e) : e∈view v a c xs ↔
    ∃ p∈xs,relevant a c p=true ∧ ∃ t,DemandTime.stamp v p.notice=some t ∧ dated p t=e := by
  have aux (s : Option Moment) (t : Moment) : t∈s.toList ↔ s=some t := by
    cases s <;> simp [Option.toList] <;> exact eq_comm
  simp only [view,letters,Joint.collect,List.mem_filter,List.mem_map,aux,and_assoc]

def Admissible (v a c xs) :=
  (∀ p∈xs,relevant a c p=true → sound v a c p=true) ∧
    Many.Distinct ((letters a c xs).map (fun p => p.notice.uid))

theorem accepted (v a c xs) : valid v a c xs=true ↔ Admissible v a c xs := by
  simp [valid,Admissible,letters,List.all_eq_true,List.mem_filter,Many.distinct_iff]

def separate (a c ps xs) :=
  EventKeys.disjoint ((letters a c ps).map Packet.notice) (scope a ⟨[],xs⟩ c).handovers

theorem apart (a c ps xs) : separate a c ps xs=true ↔
    ∀ p∈ps,relevant a c p=true → ∀ x∈xs,x.deal=a.debt.file.deal →
    x.time.through c=true → x.what.forKey=a.debt.file.key → p.notice.uid≠x.uid := by
  simp [separate,EventKeys.disjoint_iff,letters,List.mem_map,List.mem_filter,scope,Trace.snapshot,and_assoc]
  constructor
  · exact fun h p m k => h _ p m k rfl
  rintro h _ p m k rfl
  exact h p m k



def partialFile (v : Clock) (a : FileAt) (c : Moment) (ps : List Packet) :=
  let ls := letters a c ps
  Many.distinct (ls.map (fun p => p.notice.uid)) &&
    ls.all fun p => sound v a c p ||
      (p.notice.what.received.isNone && (p.delivery==Evidence.unknown || p.delivery==Evidence.no))

def known (v : Clock) (a : FileAt) (c : Moment) (ps : List Packet) (t : Moment) :=
  (letters a c ps).all fun p =>
    sound v a c p || t.earlier p.notice.time ||
      (p.delivery==Evidence.no && p.notice.what.received.isNone && t.through p.untilDate)

def cleared (v u w a c ps xs) :=
  let r := scope a ⟨view v a c ps,xs⟩ c
  safe u w a r.demands (known v a c ps) (start a) r.handovers

def permits (v u w a c ps xs) := valid v a c ps ||
  (partialFile v a c ps && cleared v u w a c ps xs)

theorem permits_iff (v u w a c ps xs) :
    permits v u w a c ps xs=true ↔
      Admissible v a c ps ∨ partialFile v a c ps=true ∧ cleared v u w a c ps xs=true := by
  simp [permits,accepted]

def consider (v : Clock) (u : Effect) (w : Priority) (a : FileAt) (c : Moment)
    (ps : List Packet) (xs : List Wire) :=
  if permits v u w a c ps xs && separate a c ps xs then evaluate u w a ⟨view v a c ps,xs⟩ c else none

theorem result (v u w a c ps xs z) :
    consider v u w a c ps xs=some z ↔ (permits v u w a c ps xs=true ∧ separate a c ps xs=true) ∧
      let r := scope a ⟨view v a c ps,xs⟩ c
      Coherent a r ∧ Moves u w a r.demands (start a) r.handovers z := by
  simp only [consider,Bool.and_eq_true,←evaluate_iff]
  split <;> simp_all

def noLetter (v a c) (ps : List Packet) := ∀ p∈ps,relevant a c p=true →
  ∀ t,DemandTime.stamp v p.notice=some t →
    live a (debtor a) (after c) (dated p t)=false

theorem choice (v a c ps) : FreePayment.Silent a (view v a c ps) c ↔ noLetter v a c ps := by
  constructor
  · intro h p m r t d
    exact h _ ((projected ..).mpr ⟨p,m,r,t,d,rfl⟩)
  intro h e i
  obtain ⟨p,m,r,t,d,rfl⟩ := (projected ..).mp i
  exact h p m r t d

theorem anyCreditor (v u w a c ps i p) (h : noLetter v a c ps) :
    consider v u w a c ps [FreePayment.hand a i c p]=some ⟨0,[(p,a.debt.file.face)],0⟩ ↔
      (permits v u w a c ps [FreePayment.hand a i c p]=true ∧ separate a c ps [FreePayment.hand a i c p]=true) ∧ FreePayment.Opened a ∧ p∈a.debt.file.group.holders.ids := by
  rw [←FreePayment.reaches u w a (view v a c ps) i c p ((choice ..).mpr h)]
  unfold consider FreePayment.event
  rw [←Bool.and_eq_true]
  split <;> simp_all

theorem retained {v u w a c ps xs z} (h : consider v u w a c ps xs=some z)
    (notFull : valid v a c ps=false) (ys : List Letter)
    (fixed : ∀ t,known v a c ps t=true →
      Local t (scope a ⟨view v a c ps,xs⟩ c).demands ys) :
    z.due=0 ∧ walk u w a ys (start a) (scope a ⟨view v a c ps,xs⟩ c).handovers=some z := by
  obtain ⟨⟨g,_⟩,_,m⟩ := (result ..).mp h
  simp only [permits,notFull,Bool.false_or,Bool.and_eq_true] at g
  obtain ⟨s,y,k,d⟩ := stable g.2 fixed
  have e := (walk_iff ..).mpr m
  rw [←s,e]
  exact ⟨Option.some.inj (e.symm.trans k) ▸ d,rfl⟩
end Dogma.Plural.Active.Mail
