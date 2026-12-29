import Dogma.RoutingLossFlow



set_option autoImplicit false
namespace Dogma.RoutingLoss
open Recipient Redress
open Redress.WrongPay (Story)
open Verification Verification.Request



def amount (v : Reading) (s : Story) (t : Moment) (n : Nat) :=
  if s.payment.time.through t then
    if atSource v s.receiver s.payment then s.payment.what.units else n
  else 0

def ledger (o : Origin) (v : Reading) (s : Story) (t : Moment) : Option Account :=
  if (towards s.receiver s.payment).direct s.payment && Trace.ordered (s.payment::s.later) then
    (run o s.receiver s.payment t s.later (start s.payment)).map fun r =>
      settle s.receiver.bond.units (amount v s t r.reached)
  else none


def BalanceAt (v : Reading) (s : Story) (t : Moment) (n : Nat) (a : Account) :=
  let eq := fun k => Balances s.receiver.bond.units k a
  (s.payment.time.through t=false → eq 0) ∧
  (s.payment.time.through t=true →
    (Protected v s.receiver s.payment → eq s.payment.what.units) ∧
    (¬Protected v s.receiver s.payment → eq n))

def Record (o : Origin) (v : Reading) (s : Story) (t : Moment) (a : Account) :=
  Qualifies (towards s.receiver s.payment) s.payment ∧ Trace.Admissible (s.payment::s.later) ∧
  ∃ z, Travels o s.receiver s.payment t (opening s.payment) s.later z ∧
    BalanceAt v s t z.reached a

theorem balanceAt_iff (v s t n a) :
    settle s.receiver.bond.units (amount v s t n) = a ↔ BalanceAt v s t n a := by
  rw [settle_iff]
  simp only [BalanceAt,amount,← source_iff]
  cases s.payment.time.through t <;> cases atSource v s.receiver s.payment <;> simp

theorem calculation (o v s t a) : ledger o v s t=some a ↔
    Qualifies (towards s.receiver s.payment) s.payment ∧ Trace.Admissible (s.payment::s.later) ∧
    ∃ r, run o s.receiver s.payment t s.later (start s.payment)=some r ∧
      settle s.receiver.bond.units (amount v s t r.reached)=a := by
  unfold ledger
  split
  · next h =>
    simp only [Bool.and_eq_true,direct_iff,Trace.ordered_iff] at h
    simp [h.1,h.2,Option.map_eq_some']
  · next h =>
    simp only [Bool.and_eq_true,direct_iff,Trace.ordered_iff] at h
    exact ⟨nofun,fun ⟨d,p,_⟩ => False.elim (h ⟨d,p⟩)⟩

theorem ledger_iff (o v s t a) : ledger o v s t=some a ↔ Record o v s t a := by
  rw [calculation,Record]
  simp only [← start_view,← run_iff,← balanceAt_iff]
  constructor
  · rintro ⟨d,p,r,h,e⟩; exact ⟨d,p,r.view,⟨r,h,rfl⟩,e⟩
  · rintro ⟨d,p,z,⟨r,h,rfl⟩,e⟩; exact ⟨d,p,r,h,e⟩

theorem totals (o v s t a) (h : Record o v s t a) :
    a.credited + a.openAmount = s.receiver.bond.units ∧
    a.credited + a.extra ≤ s.payment.what.units ∧
    (a.openAmount=0 ∨ a.extra=0) ∧
    ∃ r, run o s.receiver s.payment t s.later (start s.payment)=some r ∧
      mass r.cash + r.reached = s.payment.what.units ∧
      (s.payment.time.through t=true →
        (Protected v s.receiver s.payment → a.credited+a.extra=s.payment.what.units) ∧
        (¬Protected v s.receiver s.payment →
          a.credited+a.extra=r.reached ∧ a.credited+a.extra+mass r.cash=s.payment.what.units)) := by
  obtain ⟨_,_,r,w,e⟩ := (calculation ..).mp ((ledger_iff ..).mpr h)
  have k := stock _ _ _ _ _ _ w
  obtain ⟨face,n,one⟩ := (settle_iff ..).mp e
  refine ⟨face,?_,one,r,w,k,?_⟩
  · rw [n,amount]
    split <;> first | split <;> omega | omega
  · intro g
    rw [n,amount,if_pos g,← source_iff]
    cases atSource v s.receiver s.payment <;> simp <;> omega


theorem prior (o v s m t a) (mt : m.through t = true) (h : Record o v s t a) :
    ∃ b, Record o v s m b ∧ a.openAmount ≤ b.openAmount := by
  obtain ⟨d,p,r,w,rfl⟩ := (calculation ..).mp ((ledger_iff ..).mpr h)
  have ord : Trace.Admissible s.later := by cases p; assumption
  obtain ⟨u,g,l⟩ := earlier _ _ _ _ _ _ _ _ mt ord w
  refine ⟨_,(ledger_iff ..).mp ((calculation ..).mpr ⟨d,p,u,g,rfl⟩),?_⟩
  have mono : amount v s m u.reached ≤ amount v s t r.reached := by
    unfold amount
    split
    · next ym =>
      have yt : s.payment.time.through t=true := by
        simp only [Moment.through_iff] at ym mt ⊢
        omega
      rw [if_pos yt]
      split <;> omega
    · exact Nat.zero_le _
  simp only [settle]
  omega



private def remedy (s : Story) (t : Moment) (previous : Option Account) :=
  let i := s.fault.breach
  previous.bind fun a =>
    if Fault.attributed s.fault && i.debt==s.receiver.bond && i.kind==Breach.missing &&
        s.payment.time.through i.event && i.event.through t && decide (0<a.openAmount)
    then Fault.award .business .text s.fault t s.harm else none

def historical (o v) (s : Story) (t : Moment) :=
  remedy s t (ledger o v s s.fault.breach.event)

theorem oldRule (o v s t)
    (same : ledger o v s s.fault.breach.event = WrongPay.ledger v s s.fault.breach.event) :
    historical o v s t = WrongPay.historical v s t := by
  rw [historical,same]; rfl

def Grounds (o : Origin) (v : Reading) (s : Story) (t : Moment) (b : Bond) :=
  let i := s.fault.breach
  (∃ a, Record o v s i.event a ∧ 0<a.openAmount) ∧
  i.debt.debtor≠i.debt.creditor ∧ i.event.through s.fault.wrongful.atTime=true ∧
  i.debt=s.receiver.bond ∧ i.kind=.missing ∧ s.payment.time.through i.event=true ∧
  i.event.through t=true ∧ Fault.liable (Fault.resolve .business .text s.fault t)=.yes ∧
  Interest i t s.harm ∧ s.harm.id≠i.debt.key ∧ newDuty i s.harm=b

theorem historical_iff (o v s t b) : historical o v s t=some b ↔ Grounds o v s t b := by
  have test (c : Bool) (a : Option Bond) : (if c then a else none)=some b ↔ c=true ∧ a=some b := by
    cases c <;> simp
  simp only [historical,remedy,Option.bind_eq_some,test]
  simp only [Bool.and_eq_true,
    Fault.attributed_iff,Fault.attach,beq_iff_eq,decide_eq_true_eq,ledger_iff,Grounds,and_assoc]
  constructor
  · rintro ⟨a,h,d,w,e,k,p,m,g,rest⟩
    exact ⟨⟨a,h,g⟩,d,w,e,k,p,m,rest⟩
  · rintro ⟨⟨a,h,g⟩,d,w,e,k,p,m,rest⟩
    exact ⟨a,h,d,w,e,k,p,m,g,rest⟩

def claim (o v s t) := (ledger o v s t).bind fun _ => historical o v s t
def principal (o v s t) := (ledger o v s t).bind (stillOwed s.receiver.bond)

theorem claim_iff (o v s t b) : claim o v s t=some b ↔
    (∃ a, Record o v s t a) ∧ Grounds o v s t b := by
  simp only [claim,Option.bind_eq_some,ledger_iff,historical_iff]
  exact ⟨fun ⟨a,h,k⟩ => ⟨⟨a,h⟩,k⟩,fun ⟨⟨a,h⟩,k⟩ => ⟨a,h,k⟩⟩

def Outstanding (b : Bond) (a : Account) (d : Demand) :=
  0 < a.openAmount ∧ d=⟨b.creditor,b.debtor,b.conduct,b.object,a.openAmount⟩

theorem principal_iff (o v s t d) : principal o v s t=some d ↔
    ∃ a, Record o v s t a ∧ Outstanding s.receiver.bond a d := by
  simp only [principal,Option.bind_eq_some,ledger_iff,remains,Outstanding]

theorem separateDuty (o v s t b) (h : Grounds o v s t b) :
    b.key≠s.receiver.bond.key ∧ b.source=s.receiver.bond.key ∧
    b.basis=.derived s.receiver.bond.key ∧ b.debtor=s.receiver.bond.debtor ∧
    b.creditor=s.receiver.bond.creditor ∧ b.units=s.harm.units ∧
    b.object=.money s.harm.currency ∧ s.harm.linked=true ∧
    s.harm.atTime.inside s.fault.breach.event t=true := by
  obtain ⟨_,_,_,e,_,_,_,_,interest,ne,rfl⟩ := h
  obtain ⟨_,time,_,_,_,_,link,_⟩ := interest
  rw [←e]
  exact ⟨ne,rfl,rfl,rfl,rfl,rfl,rfl,link,time⟩

theorem timely (o v s t a) (mt : s.fault.breach.event.through t=true)
    (now : Record o v s t a)
    (full : ∃ b, Record o v s s.fault.breach.event b ∧ b.openAmount=0) :
    a.openAmount=0 ∧ principal o v s t=none ∧ claim o v s t=none := by
  obtain ⟨b,h,j⟩ := full
  obtain ⟨c,g,le⟩ := prior _ _ _ _ _ _ mt now
  have unique : ∀ z, Record o v s s.fault.breach.event z → z=b :=
    fun _ u => Option.some.inj (((ledger_iff ..).mpr u).symm.trans ((ledger_iff ..).mpr h))
  rw [unique c g,j] at le
  have zero := Nat.eq_zero_of_le_zero le
  refine ⟨zero,?_,?_⟩
  · rw [principal,(ledger_iff ..).mpr now]
    simp [stillOwed,zero]
  · cases w : claim o v s t with
    | none => rfl
    | some d =>
      obtain ⟨_,⟨k,e,pos⟩,_⟩ := (claim_iff ..).mp w
      rw [unique k e,j] at pos
      exact False.elim (Nat.lt_irrefl _ pos)

abbrev Answer := Verification.Request.Result × Option Bond



def evaluate (o : Origin) (v : Reading) (l : Limits) (s : Story)
    (xs : List (Item Ask)) (t : Moment) : Option Answer :=
  let h := Cut.history s t
  if scope s.receiver s.payment s.later xs t then
    (ledger o v h t).map fun a =>
      (rights l s.receiver.bond s.payment (before t xs) a, historical o v h t)
  else none

def Visible (s : Story) (xs : List (Item Ask)) (t : Moment) :=
  s.receiver.bond.debtor ≠ s.receiver.bond.creditor ∧
  s.payment.what.recipient ≠ s.receiver.bond.debtor ∧ s.payment.time.through t = true ∧
  Trace.Admissible (before t xs) ∧
  ∀ u ∈ before t xs, ∀ y ∈ s.payment::before t s.later, u.uid ≠ y.uid

theorem visible_iff (s xs t) : scope s.receiver s.payment s.later xs t=true ↔ Visible s xs t := by
  simp [scope,Visible,Trace.ordered_iff,EventKeys.disjoint_iff,and_assoc]

def Effects (l : Limits) (b : Bond) (e : Pay) (xs : List (Item Ask))
    (z : Verification.Request.Result) :=
  let applies := l.agreement=false ∧ l.usage=false ∧ l.nature=false
  let asked := ∃ u∈xs, Relevant b e u
  (z.entitled=true ↔ applies) ∧ (z.asked=true ↔ asked) ∧
  (z.answerDue=true ↔ asked ∧ applies) ∧ (z.bearsRisk=true ↔ ¬asked ∧ applies) ∧
  ∀ d, z.claim=some d ↔ Outstanding b z.account d

private theorem option_ext {α : Type} (x y : Option α) :
    x=y ↔ ∀ a, y=some a ↔ x=some a := by
  constructor
  · rintro rfl a; exact Iff.rfl
  · intro h
    cases x with
    | some a => exact ((h a).mpr rfl).symm
    | none =>
      cases y with
      | none => rfl
      | some a => exact (h a).mp rfl

theorem effects_iff (l b e xs a z) : rights l b e xs a=z ↔ a=z.account ∧ Effects l b e xs z := by
  have bool (x y : Bool) : x=y ↔ (y=true ↔ x=true) := by cases x <;> cases y <;> decide
  rcases z with ⟨i,j,k,r,m,c⟩
  simp only [rights,Verification.Request.Result.mk.injEq,Effects,Outstanding]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [ask_iff,request,provide_iff,risk_iff,← Bool.not_eq_true,remains,true_and,implies_true]
  · rintro ⟨rfl,u,v,w,g,d⟩
    exact ⟨(bool ..).mpr (u.trans (ask_iff _).symm),
      (bool ..).mpr (v.trans (request ..).symm),
      (bool ..).mpr (by rw [provide_iff,request];exact w),
      (bool ..).mpr (by rw [risk_iff,← Bool.not_eq_true,request];exact g),
      rfl,(option_ext ..).mpr fun x => (d x).trans (remains ..).symm⟩

def Permitted (o : Origin) (v : Reading) (l : Limits) (s : Story) (xs : List (Item Ask))
    (t : Moment) (z : Answer) :=
  Visible s xs t ∧ Record o v (Cut.history s t) t z.1.account ∧
  Effects l s.receiver.bond s.payment (before t xs) z.1 ∧
  ∀ b, z.2=some b ↔ Grounds o v (Cut.history s t) t b

theorem evaluate_iff (o v l s xs t z) :
    evaluate o v l s xs t = some z ↔ Permitted o v l s xs t z := by
  cases z with
  | mk p q =>
    unfold evaluate Permitted
    dsimp only
    split
    · next h =>
      have duty : historical o v (Cut.history s t) t=q ↔
          ∀ b, q=some b ↔ Grounds o v (Cut.history s t) t b := by
        rw [option_ext]
        simp only [historical_iff]
      simp only [Option.map_eq_some',Prod.mk.injEq,ledger_iff,effects_iff,duty,
        (visible_iff ..).mp h,true_and]
      constructor
      · rintro ⟨a,u,⟨rfl,g⟩,k⟩; exact ⟨u,g,k⟩
      · rintro ⟨u,g,k⟩; exact ⟨_,u,⟨rfl,g⟩,k⟩
    · next h => simp [mt (visible_iff ..).mpr h]

theorem rejected_iff (o v l s xs t) : evaluate o v l s xs t = none ↔
    ¬(Visible s xs t ∧ ∃ a, Record o v (Cut.history s t) t a) := by
  simp only [evaluate,← visible_iff,← ledger_iff]
  cases scope s.receiver s.payment s.later xs t <;>
    cases ledger o v (Cut.history s t) t <;> simp

theorem independent (o v s t l l' xs ys p q)
    (u : evaluate o v l s xs t=some p) (w : evaluate o v l' s ys t=some q) :
    p.1.account=q.1.account ∧ p.1.claim=q.1.claim ∧ p.2=q.2 := by
  obtain ⟨_,a,g,k⟩ := (evaluate_iff ..).mp u
  obtain ⟨_,b,d,j⟩ := (evaluate_iff ..).mp w
  have same := Option.some.inj (((ledger_iff ..).mpr a).symm.trans ((ledger_iff ..).mpr b))
  refine ⟨same,(option_ext ..).mpr ?_,(option_ext ..).mpr fun e => (j e).trans (k e).symm⟩
  intro e
  rw [g.2.2.2.2 e,d.2.2.2.2 e,same]




def undelivered (x : Pay) (a : Account) := x.what.units - (a.credited+a.extra)

theorem allocation (o v l s xs t z) (ok : evaluate o v l s xs t=some z) :
    let h := Cut.history s t
    let a := z.1.account
    a.credited+a.openAmount = s.receiver.bond.units ∧
    a.credited+a.extra+undelivered s.payment a = s.payment.what.units ∧
    (Protected v s.receiver s.payment → undelivered s.payment a=0) ∧
    (¬Protected v s.receiver s.payment →
      ∃ r, run o s.receiver s.payment t h.later (start s.payment)=some r ∧
        a.credited+a.extra=r.reached ∧ undelivered s.payment a=mass r.cash) := by
  obtain ⟨vis,h,_⟩ := (evaluate_iff ..).mp ok
  obtain ⟨face,cap,_,r,q,_,step⟩ := totals _ _ _ _ _ h
  obtain ⟨good,bad⟩ := step vis.2.2.1
  dsimp only [Cut.history] at *
  refine ⟨face,?_,?_,?_⟩
  · unfold undelivered; omega
  · intro p; rw [undelivered,good p,Nat.sub_self]
  · intro p
    obtain ⟨u,k⟩ := bad p
    exact ⟨r,q,u,by rw [undelivered,← k,Nat.add_sub_cancel_left]⟩

theorem noRepeat (o v l s xs t z) (ok : evaluate o v l s xs t=some z) :
    Trace.Admissible (s.payment::before t s.later) ∧
    ∀ a∈s.payment::before t s.later, ∀ b∈s.payment::before t s.later, a.uid=b.uid → a=b :=
  let ord := ((evaluate_iff ..).mp ok).2.1.2.1
  ⟨ord,fun _ i _ j e => Trace.unique_id ord i j e⟩



def arrivals (o : Origin) (s : Story) (t : Moment) :=
  totalOf o s.receiver s.payment t (delivered s.receiver) s.later

theorem formula (o v s t a) : ledger o v s t=some a ↔
    Qualifies (towards s.receiver s.payment) s.payment ∧ Trace.Admissible (s.payment::s.later) ∧
    Covered o s.receiver s.payment t s.later ∧ BalanceAt v s t (arrivals o s t) a := by
  rw [calculation,← covered_iff,← balanceAt_iff,arrivals]
  constructor
  · rintro ⟨d,p,r,h,e⟩
    exact ⟨d,p,⟨r,h⟩,by rw [← (finalFunds _ _ _ _ _ _ h).1,e]⟩
  · rintro ⟨d,p,⟨r,h⟩,e⟩
    exact ⟨d,p,r,h,by rw [(finalFunds _ _ _ _ _ _ h).1,e]⟩



theorem duty_iff (o v l s xs t z b) (ok : evaluate o v l s xs t=some z) :
    let h := Cut.history s t
    let i := s.fault.breach
    z.2=some b ↔
      amount v h i.event (arrivals o h i.event) < s.receiver.bond.units ∧
      i.debt.debtor≠i.debt.creditor ∧ i.event.through s.fault.wrongful.atTime=true ∧
      i.debt=s.receiver.bond ∧ i.kind=.missing ∧ s.payment.time.through i.event=true ∧
      i.event.through t=true ∧ Fault.liable (Fault.resolve .business .text s.fault t)=.yes ∧
      Interest i t s.harm ∧ s.harm.id≠i.debt.key ∧ newDuty i s.harm=b := by
  obtain ⟨_,a,_,e⟩ := (evaluate_iff ..).mp ok
  have gap (c : Account) (g : Record o v (Cut.history s t) s.fault.breach.event c) :
      0<c.openAmount ↔ amount v (Cut.history s t) s.fault.breach.event
        (arrivals o (Cut.history s t) s.fault.breach.event) < s.receiver.bond.units := by
    have w := ((formula ..).mp ((ledger_iff ..).mpr g)).2.2.2
    rw [← (balanceAt_iff ..).mpr w]
    simp only [settle,Cut.history]
    omega
  dsimp only
  rw [e]
  constructor
  · rintro ⟨⟨c,g,k⟩,rest⟩
    exact ⟨(gap c g).mp k,rest⟩
  · rintro ⟨k,d,w,h,m,x,y,rest⟩
    obtain ⟨c,g,_⟩ := prior _ _ _ _ _ _ y a
    exact ⟨⟨c,g,(gap c g).mpr k⟩,d,w,h,m,x,y,rest⟩

theorem visibleAmount (o v s t a) (h : Record o v s t a) :
    a = settle s.receiver.bond.units (amount v s t (arrivals o s t)) :=
  ((balanceAt_iff ..).mpr (((formula ..).mp ((ledger_iff ..).mpr h)).2.2.2)).symm

theorem samePast (o s m t) (mt : m.through t=true) :
    arrivals o (Cut.history s t) m=arrivals o s m := by
  simp only [arrivals,Cut.history,before]
  induction s.later with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter]
    split
    · rw [totalOf,totalOf,ih]
    · next after =>
      have outside : ¬Leg o s.receiver s.payment m y := by
        intro leg
        have ym := leg.2.1
        simp only [← Bool.not_eq_true,Moment.through_iff] at ym mt after
        omega
      rw [ih,totalOf,if_neg (fun h => outside ((select_iff ..).mp h)),Nat.zero_add]



theorem timelyCut (o v l s xs t p q) (mt : s.fault.breach.event.through t=true)
    (thenOk : evaluate o v l s xs s.fault.breach.event=some p)
    (full : p.1.account.openAmount=0) (nowOk : evaluate o v l s xs t=some q) :
    q.1.account.openAmount=0 ∧ q.1.claim=none ∧ q.2=none := by
  obtain ⟨_,earlierRecord,_,_⟩ := (evaluate_iff ..).mp thenOk
  obtain ⟨_,current,rights,loss⟩ := (evaluate_iff ..).mp nowOk
  obtain ⟨a,g,le⟩ := prior _ _ _ _ _ _ mt current
  have reflTime : s.fault.breach.event.through s.fault.breach.event=true := by
    simp [Moment.through_iff]
  have same : a=p.1.account := by
    rw [visibleAmount _ _ _ _ _ g,visibleAmount _ _ _ _ _ earlierRecord,
        samePast _ _ _ _ mt,samePast _ _ _ _ reflTime]
    rfl
  rw [same,full] at le
  have zero := Nat.eq_zero_of_le_zero le
  refine ⟨zero,(option_ext ..).mpr ?_,(option_ext ..).mpr ?_⟩
  · intro d
    simp [rights.2.2.2.2 d,Outstanding,zero]
  · intro b
    rw [loss]
    refine ⟨nofun,?_⟩
    rintro ⟨⟨u,h,pos⟩,_⟩
    have eq : u=a := Option.some.inj (((ledger_iff ..).mpr h).symm.trans ((ledger_iff ..).mpr g))
    rw [eq,same,full] at pos
    exact False.elim (Nat.lt_irrefl _ pos)

private theorem careRun (o f x t ys a c) :
    run o {f with careful:=c} x t ys a=run o f x t ys a := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih => rw [run,run,ih,ih];rfl



theorem riskAndPrincipal (o v l s xs t c d loss) :
    (evaluate o v l {(WrongPay.Effect.alter s c d) with harm:=loss} xs t).map Prod.fst =
    (evaluate o v l s xs t).map Prod.fst := by
  have eq : ledger o v (Cut.history {(WrongPay.Effect.alter s c d) with harm:=loss} t) t =
      ledger o v (Cut.history s t) t := by
    simp only [ledger,Cut.history,WrongPay.Effect.alter,careRun]
    rfl
  simp only [evaluate,eq]
  dsimp only [WrongPay.Effect.alter,scope]
  split
  · cases ledger o v (Cut.history s t) t <;> rfl
  · rfl

end Dogma.RoutingLoss
