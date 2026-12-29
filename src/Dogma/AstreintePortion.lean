import Dogma.AstreintePortionClock



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Portion
open Preserve (Matter)
open Cut (Entry Reading past)



inductive Basis where | full | first deriving Repr, DecidableEq

structure Terms where
  basis : Basis
  collection : Bool
  mode : Entry → Option ModeOfReceipt

def target (p : Terms) (b : Bond) : Nat :=
  match p.basis with | .full => b.units | .first => 1



def canCollect (p : Terms) (r : Record) (u : Moment) :=
  p.collection && r.forceAfter.any (fun g => finalAt r g && g.earlier u)

def Collection (p : Terms) (r : Record) (u : Moment) :=
  p.collection=true ∧ ∃ g, r.forceAfter=some g ∧
    (∃ d, r.effective=some d ∧ d.through g=true) ∧ g.earlier u=true

theorem collection_iff (p r t) : canCollect p r t=true ↔ Collection p r t := by
  cases a : r.forceAfter <;> simp [canCollect,Collection,a,Option.any,finality]

def classified (p : Terms) (r : Record) (e : Entry) :=
  r.x.case.date.earlier e.time &&
    (p.mode e==some .voluntary || (p.mode e==some .enforced && canCollect p r e.time))

def Classified (p : Terms) (r : Record) (e : Entry) :=
  r.x.case.date.earlier e.time=true ∧
    (p.mode e=some .voluntary ∨ p.mode e=some .enforced ∧ Collection p r e.time)

theorem classified_iff (p r e) : classified p r e=true ↔ Classified p r e := by
  simp [classified,Classified,collection_iff]




def acceptsBook (w : Reading) (p : Terms) (m : Matter) (r : Record) :=
  Preserve.admissible m && Cut.connects m r.x.case.suit r.x.case.date &&
  Cut.ready w r m.t && Foreign.money m.i.debt.object &&
  m.given==none && r.delivered==none && r.x.case.suit.closed==none &&
  r.x.case.suit.completed==none && r.forceAfter.all (finalAt r) &&
  m.cash.all (fun e => !m.i.debt.direct e || classified p r e) &&
  decide (volume m.i.debt m.t m.cash ≤ m.i.debt.units)

def Valid (w : Reading) (p : Terms) (m : Matter) (r : Record) :=
  Preserve.Original m ∧ Cut.Linked m r.x.case.suit r.x.case.date ∧
  Cut.Ready w r m.t ∧ (∃ k, m.i.debt.object=.money k) ∧
  m.given=none ∧ r.delivered=none ∧ r.x.case.suit.closed=none ∧
  r.x.case.suit.completed=none ∧
  (∀ g, r.forceAfter=some g → ∃ d, r.effective=some d ∧ d.through g=true) ∧
  (∀ e∈m.cash, Qualifies m.i.debt e → Classified p r e) ∧
  volume m.i.debt m.t m.cash ≤ m.i.debt.units

theorem valid_iff (w p m r) : acceptsBook w p m r=true ↔ Valid w p m r := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  cases k : r.forceAfter <;>
    simp only [acceptsBook,Valid,Bool.and_eq_true,Preserve.original,Cut.linked,Cut.valid,
      Foreign.money_iff,beq_iff_eq,k,Option.all,List.all_eq_true,imp,direct_iff,
      classified_iff,decide_eq_true_eq,finality,and_assoc] <;> simp

theorem Valid.face {w p m r} (h : Valid w p m r) : 0<m.i.debt.units := by
  rw [←h.2.1.1]
  exact h.2.2.1.1.1.1.2.2.1

theorem Valid.rows {w p m r} (h : Valid w p m r) : Trace.Admissible m.cash :=
  h.1.2.2.2.1

theorem Valid.parts {w p m r} (h : Valid w p m r) :
    (∀ e∈m.cash, Qualifies m.i.debt e → Classified p r e) ∧
    volume m.i.debt m.t m.cash ≤ m.i.debt.units :=
  h.2.2.2.2.2.2.2.2.2

theorem Valid.targetPos {w p m r} (h : Valid w p m r) : 0<target p m.i.debt := by
  cases a : p.basis <;> simp [target,a,h.face]



structure Status where
  principal : Account
  voluntary : Nat
  enforced : Nat
  completed : Option Moment
  capped : Option Moment
  effective : Bool
  mayPay : Bool
  mustPay : Bool
  mayCollect : Bool
  deriving Repr, DecidableEq

def byMode (p : Terms) (xs : Cash) (k : ModeOfReceipt) :=
  xs.filter fun e => p.mode e == some k

def status (p : Terms) (m : Matter) (r : Record) : Status :=
  let b := m.i.debt
  let live := decide (volume b m.t m.cash < b.units)
  ⟨Dogma.balance b m.t m.cash,
   volume b m.t (byMode p m.cash .voluntary),volume b m.t (byMode p m.cash .enforced),
   cross b b.units m.cash,cross b (target p b) m.cash,finalAt r m.t,
   r.x.case.date.through m.t && live,finalAt r m.t && live,canCollect p r m.t && live⟩

def AtVolume (b : Bond) (m : Matter) (n : Nat) : Option Moment → Prop
  | none => ∃ k, Received b m.t m.cash k ∧ k<n
  | some d => First b m.cash n d

def Short (b : Bond) (m : Matter) := ∃ k, Received b m.t m.cash k ∧ k<b.units

def Describes (p : Terms) (m : Matter) (r : Record) (s : Status) :=
  let b := m.i.debt
  (∃ k, Received b m.t m.cash k ∧ Balances b.units k s.principal) ∧
  Received b m.t (byMode p m.cash .voluntary) s.voluntary ∧
  Received b m.t (byMode p m.cash .enforced) s.enforced ∧
  AtVolume b m b.units s.completed ∧ AtVolume b m (target p b) s.capped ∧
  (s.effective=true ↔ ∃ d,r.effective=some d ∧ d.through m.t=true) ∧
  (s.mayPay=true ↔ r.x.case.date.through m.t=true ∧ Short b m) ∧
  (s.mustPay=true ↔ (∃ d,r.effective=some d ∧ d.through m.t=true) ∧ Short b m) ∧
  (s.mayCollect=true ↔ Collection p r m.t ∧ Short b m)



def clock (r : Record) (d : Option Moment) := Cut.closing (Cut.plain (Cut.bench r)) d

structure Answer where
  main : Status
  accrued : Nat
  fee : Account
  deriving Repr, DecidableEq

def audit (w : Reading) (p : Terms) (m : Matter) (r : Record) : Option Answer :=
  if acceptsBook w p m r then
    let s := status p m r
    let c := clock r s.capped
    (Cut.bill c m.t m.cash).map (fun z => ⟨s,Cut.accrued c m.t,z⟩)
  else none

def run (w : Reading) (p : Terms) (m : Matter) (r : Record) :=
  audit w p (past m) (Cut.view r m.t)

def ReadingAt (w : Reading) (p : Terms) (m : Matter) (r : Record) (a : Answer) :=
  let c := clock r a.main.capped
  Valid w p m r ∧ Describes p m r a.main ∧
  (∃ u, Cut.Boundary c m.t u ∧ ∃ k, OpenDays (Cut.plain c) u k ∧ c.award*k=a.accrued) ∧
  Cut.Bill c m.t m.cash a.fee

theorem atVolume_iff (b m n o) (ord : Trace.Admissible (past m).cash) (pos : 0<n) :
    cross b n (past m).cash=o ↔ AtVolume b (past m) n o := by
  cases o with
  | none =>
    change cross b n (m.cash.filter fun e => e.time.through m.t)=none ↔ _
    rw [unfinished b m.cash n m.t ord pos]
    simp only [AtVolume,←received_iff,exists_eq_left']
    exact (congrArg (· < n) (visibleVolume b m.cash m.t m.t (Cut.reflTime _))).symm.to_iff
  | some d => exact first_iff _ _ _ _ ord pos

theorem description (w p m r s) (h : Valid w p (past m) r) :
    status p (past m) r=s ↔ Describes p (past m) r s := by
  have bb (x y : Bool) : (y=true ↔ x=true) ↔ x=y := by cases x <;> cases y <;> simp
  have small (b : Bond) (u : Matter) :
      Short b u ↔ decide (volume b u.t u.cash < b.units)=true := by
    simp only [Short,←received_iff,exists_eq_left',decide_eq_true_eq]
  cases s
  simp only [status,Status.mk.injEq,Describes,Dogma.balance,←settle_iff,exists_eq_left',
    ←atVolume_iff _ m _ _ h.rows h.face,←atVolume_iff _ m _ _ h.rows h.targetPos,
    small,←received_iff,←finality,←collection_iff,
    ←Bool.and_eq_true,bb]

theorem result (w p m r a) : run w p m r=some a ↔ ReadingAt w p (past m) (Cut.view r m.t) a := by
  cases a with
  | mk s n z =>
    by_cases h : Valid w p (past m) (Cut.view r m.t)
    · simp only [run,audit,if_pos ((valid_iff ..).mpr h),ReadingAt,h,true_and,
        ←description _ _ _ _ _ h,←Cut.formula,←Cut.account]
      cases g : Cut.bill (clock (Cut.view r m.t) (status p (past m) (Cut.view r m.t)).capped)
          (past m).t (past m).cash <;> simp only [Option.map,Option.some.injEq,Answer.mk.injEq]
      · exact ⟨fun u => by contradiction,fun ⟨j,_,k⟩ => by rw [←j,g] at k; contradiction⟩
      · apply and_congr_right
        intro j
        rw [←j,g,Option.some.injEq]
    · simp [run,audit,valid_iff,h,ReadingAt]

theorem future (w p m r xs) (h : ∀ e∈xs,m.t.earlier e.time=true) :
    run w p {m with cash := m.cash++xs} r=run w p m r := by
  simp only [run,Cut.unseen _ _ h]

theorem sameCut (w p m r m' r') (x : past m=past m') (y : Cut.view r m.t=Cut.view r' m'.t) :
    run w p m r=run w p m' r' := by simp only [run,x,y]

end Dogma.Redress.Nature.Choice.Act.Portion
