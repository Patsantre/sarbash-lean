import Dogma.WritRequests




set_option autoImplicit false
namespace Dogma.DemandAgain
open Secondary Secondary.Triangle Secondary.Triangle.Opposition
open Secondary.Correspondence.Settlement
open Writ Writ.Requests



def source (p : Payment) (n : Nat) (e : Step) :=
  receipt p (match e.what with | .ask t => t.amount | .pay .. => n) e

def Attributed (p : Payment) (n : Nat) (e : Step) :=
  let a := p.x.file.relation
  match e.what with
  | .ask t => t=title p t.amount ∧ 0<t.amount
  | .pay t d => t=title p n ∧ d.giver=a.debt.debtor ∧ d.recipient=a.additional ∧
      d.forKey=p.actual.uid ∧ d.object=a.debt.object ∧ 0<d.units

theorem source_iff (p n e) : source p n e=true ↔ Attributed p n e := by
  cases w : e.what <;> simp [source,receipt,Attributed,w,and_assoc]



def Past (s : Requests.File) (n : Nat) (xs : List Step) :=
  ∀ e∈xs, Attributed s.p n e ∧ ∃ b, Conditions s e.time b



def mark (s : Requests.File) (e : Step) (k : Nat) (b : Bool) : Row :=
  ⟨e,k,k-cents e,b,if Requests.volume e ≤ k then answerFor s e b else none⟩

def insertRow (r : Row) (a : Requests.Account) : Requests.Account := ⟨r::a.rows,a.left⟩

def scan (s : Requests.File) (n : Nat) : Nat → List Step → Option Requests.Account
  | k, [] => some ⟨[],k⟩
  | k, e::es =>
    if source s.p n e && decide (cents e ≤ k) then do
      let b ← checkAt s e.time
      (scan s n (k-cents e) es).map (insertRow (mark s e k b))
    else none

theorem scan_cons (s n k e es a) :
    scan s n k (e::es)=some a ↔ Attributed s.p n e ∧ cents e≤k ∧
      ∃ b, Conditions s e.time b ∧ ∃ tail, scan s n (k-cents e) es=some tail ∧
        a=insertRow (mark s e k b) tail := by
  rw [scan,gate]
  simp only [Bool.and_eq_true,source_iff,decide_eq_true_eq,bind,Option.bind_eq_some,
    Option.map_eq_some',checkAt,tested,Conditions,and_assoc,eq_comm (a:=a)]



theorem scan_iff (s n k xs l) :
    (∃ a, scan s n k xs=some a ∧ a.left=l) ↔ Past s n xs ∧ repaid xs+l=k := by
  induction xs generalizing k with
  | nil => simp [scan,Past,repaid,eq_comm]
  | cons e es ih =>
    have splitPast : Past s n (e::es) ↔
        (Attributed s.p n e ∧ ∃ b, Conditions s e.time b) ∧ Past s n es := by
      simp [Past]
    rw [splitPast,repaid]
    constructor
    · rintro ⟨a,h,hl⟩
      obtain ⟨id,le,b,d,t,g,rfl⟩ := (scan_cons ..).mp h
      obtain ⟨past,eq⟩ := (ih _).mp ⟨t,g,hl⟩
      exact ⟨⟨⟨id,b,d⟩,past⟩,by omega⟩
    · rintro ⟨⟨⟨id,b,d⟩,past⟩,eq⟩
      obtain ⟨t,g,h⟩ := (ih (k-cents e)).mpr ⟨past,by omega⟩
      exact ⟨_,(scan_cons ..).mpr ⟨id,by omega,b,d,t,g,rfl⟩,h⟩



def ledgerAt (s : Requests.File) (xs : List Step) (c : Moment) : Option State := do
  let ys := visible xs c
  if valid s c ys then
    let t ← root s c
    let b ← checkAt s c
    let a ← scan s t.amount t.amount ys
    some ⟨t,a,b⟩
  else none

theorem ledger_iff (s xs c z) : ledgerAt s xs c=some z ↔
    Valid s c (visible xs c) ∧ Entitled s.share s.start s.clock (dated s c) s.es z.basis ∧
    Conditions s c z.met ∧ scan s z.basis.amount z.basis.amount (visible xs c)=some z.account := by
  obtain ⟨t,a,b⟩ := z
  simp only [ledgerAt,gate,Requests.valid_iff,bind,Option.bind_eq_some,Option.some.injEq,
    State.mk.injEq,root,originates,checkAt,tested,Conditions]
  constructor
  · rintro ⟨v,_,r,_,d,_,j,rfl,rfl,rfl⟩
    exact ⟨v,r,d,j⟩
  · rintro ⟨v,r,d,j⟩
    exact ⟨v,_,r,_,d,_,j,rfl,rfl,rfl⟩



def replyAgain (s : Requests.File) (xs : List Step) (q : Bill) : Option (Nat × Evidence) := do
  let z ← ledgerAt s (xs++[asking q]) q.time
  if decide (q.what.amount≤z.account.left) then
    some (z.account.left,power z.met s.objection.heldThen)
  else none

def Facts (s : Requests.File) (xs : List Step) (q : Bill) (k : Nat) :=
  let ys := visible xs q.time
  Valid s q.time (ys++[asking q]) ∧
  ∃ t, Entitled s.share s.start s.clock (dated s q.time) s.es t ∧
    Past s t.amount ys ∧ repaid ys+k=t.amount ∧
    q.what=title s.p q.what.amount ∧ 0<q.what.amount ∧ q.what.amount≤k

theorem repaid_append (xs ys : List Step) : repaid (xs++ys)=repaid xs+repaid ys := by
  induction xs with
  | nil => simp [repaid]
  | cons e es ih => simp [repaid,ih,Nat.add_assoc]

theorem decision_iff (s xs q k e) : replyAgain s xs q=some (k,e) ↔
    Facts s xs q k ∧ ∃ b, Conditions s q.time b ∧ e=power b s.objection.heldThen := by
  have last (n) : Past s n (visible xs q.time++[asking q]) ↔
      Past s n (visible xs q.time) ∧
      (q.what=title s.p q.what.amount ∧ 0<q.what.amount) ∧ ∃ b,Conditions s q.time b := by
    simp [Past,Attributed,asking,Joint.append,or_imp,forall_and]
  have total : repaid (visible xs q.time++[asking q])=repaid (visible xs q.time) := by
    simp [repaid_append,repaid,asking,cents]
  simp only [replyAgain,bind,Option.bind_eq_some,gate,Option.some.injEq,
    Prod.mk.injEq,ledger_iff,relevant]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t,a,b⟩,⟨v,o,h,r⟩,le,rfl,rfl⟩
    obtain ⟨p,u⟩ := (scan_iff ..).mp ⟨_,r,rfl⟩
    rw [total] at u
    obtain ⟨ys,⟨id,pos⟩,_⟩ := (last _).mp p
    exact ⟨⟨v,t,o,ys,u,id,pos,le⟩,b,h,rfl⟩
  · rintro ⟨⟨v,t,o,ys,u,id,pos,le⟩,b,h,rfl⟩
    obtain ⟨a,r,rfl⟩ := (scan_iff s t.amount t.amount (visible xs q.time++[asking q]) k).mpr
      ⟨(last _).mpr ⟨ys,⟨id,pos⟩,b,h⟩,total ▸ u⟩
    exact ⟨⟨t,a,b⟩,⟨v,o,h,r⟩,le,rfl,rfl⟩



def Breach (s : Requests.File) (u : Moment) :=
  ∃ j y, audit s u j=some y ∧ y.applies=true ∧
    issue s.mode s.horizon s.p.x s.notices u j=some y.order ∧
    ¬Fulfilled s.notices u s.p.actual.time y.order

theorem breach_iff {s u b} (h : Conditions s u b) :
    Breach s u ↔ b=false := by
  rw [missedAt (s:=s) (c:=u) ((tested ..).mpr h)]
  constructor
  · rintro ⟨j,y,g,a,_,no⟩
    exact ⟨j,y,g,a,fun eq => no ((performance g).1.mp eq)⟩
  · rintro ⟨j,y,g,a,no⟩
    exact ⟨j,y,g,a,onRecord g,fun acts => no ((performance g).1.mpr acts)⟩

theorem date {s xs q k} (f : Facts s xs q k) :
    s.p.actual.time.earlier q.time=true :=
  (f.1.2.2.2 (asking q) (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).2.1



theorem right_iff (s xs q k) : replyAgain s xs q=some (k,.yes) ↔
    Facts s xs q k ∧ s.objection.heldThen=.yes ∧ Breach s q.time := by
  rw [decision_iff]
  constructor
  · rintro ⟨f,b,h,eq⟩
    cases b with
    | false => exact ⟨f,eq.symm,(breach_iff h).mpr rfl⟩
    | true => contradiction
  · rintro ⟨f,old,miss⟩
    obtain ⟨j,y,g,rest⟩ := miss
    have now : s.p.actual.time.through q.time=true := by simp [Moment.through,date f]
    rcases (audited ..).mp g with ⟨_,⟨b,h⟩,_⟩|⟨late,_⟩
    · exact ⟨f,b,h,by rw [(breach_iff h).mp ⟨j,y,g,rest⟩]; exact old.symm⟩
    · rw [now] at late
      contradiction

theorem balance {s xs q k e} (ok : replyAgain s xs q=some (k,e)) :
    Earlier s.p s.objection ∧ q.what.debtor=s.objection.holder ∧
    q.what.creditor=s.p.x.file.relation.additional ∧ q.what.paid=s.p.actual.uid ∧
    0<q.what.amount ∧ q.what.amount≤k ∧
    ∃ t, root s q.time=some t ∧ repaid (visible xs q.time)+k=t.amount ∧
      t.amount≤s.p.actual.what.units ∧ t.amount≤s.p.x.demand.what.amount ∧
      t.amount≤s.p.x.file.relation.bound := by
  obtain ⟨⟨v,t,o,_,sum,id,pos,le⟩,_⟩ := (decision_iff ..).mp ok
  have base : root s q.time=some t := (originates ..).mpr o
  obtain ⟨_,_,paid,asked,cap,_⟩ := bounds base
  exact ⟨v.2.1,(congrArg Title.debtor id).trans v.2.1.1.symm,
    congrArg Title.creditor id,congrArg Title.paid id,pos,le,t,base,sum,paid,asked,cap⟩



theorem correct_iff {s : Requests.File} {xs : List Step} {q : Bill} {t : Title}
    (v : Valid s q.time (visible xs q.time++[asking q]))
    (o : Entitled s.share s.start s.clock (dated s q.time) s.es t)
    (p : Past s t.amount (visible xs q.time))
    (id : q.what=title s.p q.what.amount) (pos : 0<q.what.amount)
    (k : Nat) : replyAgain s xs q=some (k,.yes) ↔
      repaid (visible xs q.time)+k=t.amount ∧ q.what.amount≤k ∧
      s.objection.heldThen=.yes ∧ Breach s q.time := by
  rw [right_iff]
  constructor
  · rintro ⟨⟨_,u,g,_,sum,_,_,le⟩,old,miss⟩
    have same : t=u := Option.some.inj (((originates ..).mpr o).symm.trans ((originates ..).mpr g))
    exact ⟨same.symm ▸ sum,le,old,miss⟩
  · rintro ⟨sum,le,old,miss⟩
    exact ⟨⟨v,t,o,p,sum,id,pos,le⟩,old,miss⟩

end Dogma.DemandAgain
