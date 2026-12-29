import Dogma.RefusedRemainderCash
import Dogma.AnswerTurnResult
import Dogma.PartnerDealThing

set_option autoImplicit false
namespace Dogma.RefusedRemainder
open PartnerDeal Secondary Secondary.Means.Instant
open Secondary.Capital (Entry)



theorem row_iff {b d x} (ok : Bound b d x) (t : Moment) (e : Entry) :
    e ∈ rows b x.a t ↔ e ∈ b.tape ∧ e.time.through t=true ∧
      e.deal=d.deal ∧ e.what.forKey=d.what.key := by
  have h := PartnerDeal.identity ok
  rw [entered,h.2.1,h.2.2.1]

theorem distinctDeals {b d x f y} (u : Bound b d x) (v : Bound b f y) (ne : d.deal≠f.deal)
    (t z : Moment) (e : Entry) (h : e ∈ rows b x.a t) : e ∉ rows b y.a z := by
  intro k
  exact ne (((row_iff u t e).mp h).2.2.1.symm.trans ((row_iff v z e).mp k).2.2.1)



theorem identity {p b d s r} (run : assessCash p b d s=some r) :
    ∃ x y, Valid b d s x y ∧ x.a ∈ b.debts ∧ x.a.b.deal=d.deal ∧
      x.a.b.key=d.what.debt ∧ x.a.b.creditor=d.what.sender ∧ x.a.b.debtor=b.company ∧
      x.a.b.object=.money d.what.currency ∧
      x.g ∈ b.grounds ∧ x.g.link.debt=x.a.b ∧ x.g.link.additional=d.what.against ∧
      d.what.against ∈ b.members ∧ x.h ∈ b.letters ∧ x.h.request.uid=d.what.principalCall ∧
      x.h.request.deal=d.deal ∧ x.h.request.what.key=d.what.debt ∧
      x.h.request.what.creditor=d.what.sender ∧ x.h.request.what.debtor=b.company ∧
      x.h.request.time.earlier d.time=true ∧
      (∀ a, (seen x (fromCash d)).answer=some a →
        a.deal=d.deal ∧ a.what.toId=d.what.principalCall ∧
        a.what.fromParty=b.company ∧ a.what.recipient=d.what.sender) ∧
      s.bank.order.deal=d.deal ∧ s.bank.order.debt=d.what.debt ∧
      (∀ e ∈ rows b x.a d.time, Posted b x.a d.time e ∧
        e.deal=d.deal ∧ e.what.forKey=d.what.debt ∧ e.what.recipient=d.what.sender ∧
        e.what.object=.money d.what.currency) ∧
      Balances x.a.b.units (paid b x.a d.time) r.money := by
  obtain ⟨x,y,h,k,_⟩ := (report_iff ..).mp run
  obtain ⟨a,de,key,g,lk,toP,_,letter,id,hd,hk,c,m,_,prev⟩ := PartnerDeal.identity h.1.1
  obtain ⟨_,_,co,_,mem,_,_,_,sender,_,_,obj,_,_,_,_,_,reply,_,_,_,post⟩ := h.1.1.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,bk,bd,_⟩ := h.1.2.1
  refine ⟨x,y,h,a,de,key,sender.symm,co,obj.symm,g,lk,toP,mem,letter,id,hd,hk,c,m,prev,
    ?_,bd.trans de,bk.trans key,?_,k⟩
  · intro ans ha
    obtain ⟨deal,_,i,party,person,_⟩ := (valid_iff ..).mp (reply ans ha)
    exact ⟨deal.symm.trans hd,i.trans id,party.trans m,person.trans c⟩
  · intro e he
    have j := (row_iff h.1.1 d.time e).mp he
    have u := (post e he).1
    exact ⟨u,j.2.2.1,j.2.2.2,u.1.trans sender.symm,u.2.1.trans obj.symm⟩

theorem permission {p b d s r} (run : assessCash p b d s=some r)
    (yes : r.ruling.allows true=true) :
    ∃ x y, Valid b d s x y ∧ 0 < d.what.amount ∧ d.what.amount ≤ r.money.openAmount ∧
      d.what.amount + paid b x.a d.time ≤ x.a.b.units ∧
      d.what.amount + own b (fromCash d) x ≤ x.g.link.bound ∧
      d.what.amount ≤ x.h.request.what.amount ∧ Trigger x (fromCash d) d.what.amount := by
  obtain ⟨x,y,h,k,a⟩ := (report_iff ..).mp run
  have g := bounds h.1.1 (refines h.1.1 ((a true).mp yes))
  refine ⟨x,y,h,(sizes h.1.1).1,?_,g⟩
  have bound : d.what.amount + paid b x.a d.time ≤ x.a.b.units := g.1
  rw [←(settle_iff ..).mpr k]
  exact Nat.le_sub_of_add_le bound



theorem silence {b d s x y} (ok : Ready b d s x y) (p : Policy)
    (late : silent .receipt x.h.request (seen x (fromCash d)).answer d.time=true) :
    point x (fromCash d)=x.h.request.time ∧
    window x (fromCash d)=x.h.request.what.amount ∧
    assessCash p b d s=PartnerDeal.cash p b d s := by
  let w := fromCash d
  have l : silent .receipt (seen x w).request (seen x w).answer w.time=true := late
  have t : point x w=x.h.request.time := by simp only [point,l,if_true]; rfl
  refine ⟨t,?_,unchanged ok ?_ p⟩
  · change window x w=_
    simp only [window,schedule,l,if_true]
    rfl
  · change stock b w x=_
    rw [stock,t,initial ok.1]




def lettersOf (b : Book) (d : Presentation.Demand) (x : Case) (s : Sources)
    (f : Means.Instant.Facts) : Correspondence.Series :=
  let a : Docket :=
    {facts:={f with principal:=x.a.claim,birth:=x.a.birth,right:=x.a.right},
     relation:=x.g.link,history:=x.h,bank:=s.bank,
     entries:=(rows b x.a d.time).map fun e => ⟨e.uid,e.deal,e.time,.payment e.what⟩}
  ⟨a,[],d,b.full⟩

theorem gate_eq (b d x s f) (p : AnswerTurn.Effect) :
    AnswerTurn.gate p (lettersOf b d x s f)=window x (fromCash d) := by
  have eff (h : History) (t : Moment) :
      AnswerTurn.effective p t h.answer.toList=h.answer.toList := by
    cases p with
    | keep => rfl
    | replace =>
      cases h.answer with
      | none => rfl
      | some a =>
        cases k : a.what.received <;>
          simp [AnswerTurn.effective,Option.toList,List.filter,AnswerTurn.supersedes,
            Option.any,k,Moment.earlier]
  have docs : Correspondence.letters (lettersOf b d x s f) =
      (visibleHistory x.h d.time).answer.toList := by
    change Correspondence.seen (x.h.answer.toList ++ []) d.time=_
    rw [List.append_nil,Correspondence.single]
  simp only [AnswerTurn.gate,docs,eff]
  exact Correspondence.legacy .receipt (visibleHistory x.h d.time) d.time

theorem answerTurn_iff {b d x s f} (ok : Correspondence.Well .primary (lettersOf b d x s f))
    (p : AnswerTurn.Effect) (n : Nat) (positive : 0<n) :
    (AnswerTurn.preliminaryAt p (lettersOf b d x s f)=some (window x (fromCash d))) ∧
    (n ≤ window x (fromCash d) ↔ AnswerTurn.Ground p (lettersOf b d x s f) n) := by
  rw [←gate_eq b d x s f p]
  exact ⟨(AnswerTurn.preliminary_iff ..).mpr ⟨ok,(AnswerTurn.extent_iff _ _ _ ok).mp rfl⟩,
    AnswerTurn.gate_iff p _ ok n positive⟩



theorem fixedSender {b d x} (h : Bound b d x) (w : Writ) (addr : address d=address w)
    (other : w.what.body.byWhom≠d.what.body.byWhom) : select b w=none := by
  cases k : select b w with
  | none => rfl
  | some y =>
    have u := (selected ..).mp k
    have a := h.1
    rw [addr,u.1] at a
    have eq : y.a=x.a := (List.cons.inj a).1
    obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := h.2.2.2.2
    obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := u.2.2.2.2
    rw [eq] at q
    exact (other (q.trans p.symm)).elim



theorem thing {v b d q} (h : transfer v b d=some q) :
    d.what.body.against ∈ b.members ∧
    ∃ x, Bound b d x ∧ Single v b d x ∧ x.g ∈ b.grounds ∧
      x.g.link.additional=d.what.body.against ∧ d.what.body.byWhom=x.a.b.creditor ∧
      (∃ i, d.what.body.object=.thing i ∧ x.g.link.debt.object=.thing i) ∧
      (∀ bank, correct x.a.b bank=false) ∧
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
  obtain ⟨x,ok,u,g⟩ := (transfer_iff ..).mp h
  obtain ⟨_,_,_,ground,_,target,_⟩ := PartnerDeal.identity ok
  obtain ⟨_,_,_,_,mem,_,_,_,person,_⟩ := ok.2.2.2.2
  obtain ⟨⟨i,_,obj,link⟩,_,_,bank⟩ := exactObject ok u
  exact ⟨mem,x,ok,u,ground,target,person,⟨i,obj,link⟩,bank,g⟩


def resize (d : Presentation.Demand) (n : Nat) : Presentation.Demand :=
  {d with what:={d.what with amount:=n}}

theorem resized {b d s x y} (ok : Valid b d s x y) (n : Nat) (pos : 0<n) :
    Valid b (resize d n) s x y := by
  obtain ⟨⟨⟨a,g,l,t,h⟩,r⟩,fit⟩ := ok
  obtain ⟨c,i,o,m,w,f,j,v,k,u,e,z,_,tail⟩ := h
  exact ⟨⟨⟨a,g,l,t,c,i,o,m,w,f,j,v,k,u,e,z,pos,tail⟩,r⟩,fit⟩

theorem allAmounts {b d s x} (ok : Valid b d s x none)
    (empty : s.bank.funds.amount=0) (perm : s.bank.order.permit≠.conflict) (p : Policy)
    (n : Nat) (pos : 0<n) :
    let w := fromCash d
    assessCash p b (resize d n) s=some ⟨account b x.a d.time,band n (limit b w x)
      (window x w + unpaidNow b w x - stock b w x) (min (window x w) (unpaidNow b w x))⟩ :=
  everyUnit (resized ok n pos) empty perm p



theorem onReceipt {b d s x r u t} (ok : Ready b d s x none)
    (reply : (seen x (fromCash d)).answer=some r) (got : r.what.received=some u)
    (due : x.h.request.what.deadline=some t) (ontime : u.through t=true)
    (prev : u.earlier d.time=true)
    (fit : r.what.refused ≤ (account b x.a u).openAmount)
    (empty : s.bank.funds.amount=0) (perm : s.bank.order.permit≠.conflict) (p : Policy)
    (n : Nat) (pos : 0<n) :
    assessCash p b (resize d n) s=some ⟨account b x.a d.time,
      band n (x.g.link.bound - own b (fromCash d) x)
        (r.what.refused + (account b x.a d.time).openAmount - (account b x.a u).openAmount)
        (min r.what.refused (account b x.a d.time).openAmount)⟩ := by
  obtain ⟨time,size⟩ := received reply got due ontime prev
  have h : Valid b d s x none := ⟨ok,by rw [size,stock,time]; exact fit⟩
  have k := allAmounts h empty perm p n pos
  simp only [size,stock,time] at k
  exact k



theorem failedDebit {b d s x i} (ok : Ready b d s x none)
    (all : window x (fromCash d)=stock b (fromCash d) x)
    (attempt : emptyAttempt x.a.b s.bank d.time (account b x.a d.time).openAmount i=true)
    (p : Policy) :
    i.deal=d.deal ∧ i.debt=d.what.debt ∧ i.time=d.time ∧ i.accepted=true ∧ i.transferred=0 ∧
    (assessCash p b d s=some ⟨account b x.a d.time,.yes⟩ ↔
      d.what.amount + paid b x.a d.time ≤ x.a.b.units ∧
      d.what.amount + own b (fromCash d) x ≤ x.g.link.bound) := by
  obtain ⟨_,perm,_,a,_,_,k,_,t,g,_,_,z,empty⟩ := (empty_iff ..).mp attempt
  have id := PartnerDeal.identity ok.1
  refine ⟨a.trans id.2.1,k.trans id.2.2.1,t,g,z,?_⟩
  simpa only [if_true,true_iff] using full_iff ok all empty (by rw [perm]; decide) p true

end Dogma.RefusedRemainder
