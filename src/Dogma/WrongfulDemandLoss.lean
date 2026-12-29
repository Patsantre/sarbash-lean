import Dogma.WrongfulDemand

set_option autoImplicit false





namespace Dogma.Cession.WrongfulDemand
open Mail Redress






structure Cost where
  replyTo : Item Dogma.Demand
  original : Bond
  account : Statement
  gross : Loss
  without : Nat
  valued : Moment
  necessary : Evidence
  excuse : Evidence
  deriving DecidableEq, Repr

def net (x : Cost) : Loss :=
  {x.gross with units := x.gross.units - x.without}



def incident (f : File) (s : State) (n : Nat) : Incident :=
  let i := Cooperate.reverse s.current.b f.request.time
  {i with kind := .forbidden, debt := {i.debt with conduct := .abstain, units := n}}

def evidence (f : File) (t : Moment) (x : Cost) :=
  x.replyTo == f.request && x.original == f.ledger.initial.b && f.note == some x.account &&
    f.request.time.earlier x.gross.atTime &&
    x.valued.inside x.gross.atTime t && x.necessary == .yes && x.excuse == .no

def recover (f : File) (t : Moment) (s : State) (n : Nat) (x : Cost) : Option Bond :=
  consequence (incident f s n) t (net x) (evidence f t x)



def Caused (f : File) (t : Moment) (s : State) (x : Cost) (b : Bond) :=
  x.replyTo = f.request ∧ x.original = f.ledger.initial.b ∧ f.note = some x.account ∧
  f.request.time.earlier x.gross.atTime = true ∧
  x.gross.atTime.through x.valued = true ∧ x.valued.through t = true ∧
  x.necessary = .yes ∧ x.excuse = .no ∧ x.gross.linked = true ∧
  x.gross.deal = s.current.b.deal ∧ x.gross.obligation = s.current.b.key ∧
  x.gross.responsibleFor = s.current.b.creditor ∧ x.gross.victim = s.current.b.debtor ∧
  x.gross.id ≠ s.current.b.key ∧
  ∃ k : Nat, 0 < k ∧ x.without + k = x.gross.units ∧
    b = ⟨x.gross.id,s.current.b.deal,s.current.b.key,.derived s.current.b.key,
         s.current.b.creditor,s.current.b.debtor,.doAct,.money x.gross.currency,k⟩

theorem recover_iff (f t s n x b) : recover f t s n x = some b ↔ Caused f t s x b := by
  rw [recover,Redress.cause]
  simp only [Interest,incident,Cooperate.reverse,net,evidence,newDuty,Moment.inside,
    Bool.and_eq_true,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨_,_,_,deal,key,victim,actor,link,pos,reply,original,account,time,atCost,cut,need,exc,other,rfl⟩
    exact ⟨reply,original,account,time,atCost,cut,need,exc,link,deal,key,actor,victim,other,_,pos,
      by omega,by rw [deal]⟩
  · rintro ⟨reply,original,account,time,atCost,cut,need,exc,link,deal,key,actor,victim,other,k,pos,h,rfl⟩
    have fromTime : f.request.time.through x.gross.atTime = true := by
      simp [Moment.through,time]
    have toCut : x.gross.atTime.through t = true := by
      simp only [Moment.through_iff] at atCost cut ⊢
      omega
    have amount : x.gross.units - x.without = k := by omega
    exact ⟨by decide,fromTime,toCut,deal,key,victim,actor,link,by omega,reply,original,account,time,
      atCost,cut,need,exc,other,by rw [amount,deal]⟩

structure Answer where
  thenState : State
  nowState : State
  repeated : Option Nat
  damages : Option Bond
  deriving DecidableEq, Repr




def evaluate (f : File) (t : Moment) (cost : Option Cost) : Option Answer :=
  (snapshots f.ledger f.request.time t).map fun p =>
    let n := excess f t p.1
    ⟨p.1,p.2,n,n.bind fun k => cost.bind (recover f t p.1 k)⟩

def Compensation (f : File) (t : Moment) (cost : Option Cost) (s : State) (b : Bond) :=
  (∃ n, Wrong f t s n) ∧ ∃ x, cost = some x ∧ Caused f t s x b

def Allowed (f : File) (t : Moment) (cost : Option Cost) (a : Answer) :=
  Slices f.ledger f.request.time t a.thenState a.nowState ∧
  (∀ n, a.repeated = some n ↔ Wrong f t a.thenState n) ∧
  (∀ b, a.damages = some b ↔ Compensation f t cost a.thenState b)

private theorem sameOption {α : Type} {x y : Option α}
    (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem sum_iff (f t s cost b) :
    ((excess f t s).bind fun n => Option.bind cost (recover f t s n)) = some b ↔
    Compensation f t cost s b := by
  simp only [Option.bind_eq_some,excess_iff,recover_iff,Compensation,exists_and_right]

theorem evaluate_iff (f t cost a) : evaluate f t cost = some a ↔ Allowed f t cost a := by
  constructor
  · unfold evaluate
    cases h : snapshots f.ledger f.request.time t with
    | none => intro bad; cases bad
    | some p =>
      obtain ⟨s,z⟩ := p
      intro e
      cases e
      exact ⟨(snapshots_iff ..).mp h,excess_iff f t s,sum_iff f t s cost⟩
  · obtain ⟨s,z,r,d⟩ := a
    change Slices _ _ _ s z ∧ (∀ n, r = some n ↔ Wrong f t s n) ∧
      (∀ b, d = some b ↔ Compensation f t cost s b) → _
    rintro ⟨his,rp,dp⟩
    have R : excess f t s = r :=
      sameOption fun n => (excess_iff ..).trans (rp n).symm
    have D : ((excess f t s).bind fun n => cost.bind (recover f t s n)) = d :=
      sameOption fun b => (sum_iff ..).trans (dp b).symm
    unfold evaluate
    rw [(snapshots_iff ..).mpr his]
    dsimp only [Option.map]
    rw [D,R]

theorem unavailable_iff (f t cost) :
    evaluate f t cost = none ↔ ¬ ∃ s z, Slices f.ledger f.request.time t s z := by
  simp only [evaluate,← snapshots_iff]
  cases snapshots f.ledger f.request.time t with
  | none => simp
  | some p => cases p; simp


theorem award_iff (f t cost s z n b) :
    evaluate f t cost = some ⟨s,z,some n,some b⟩ ↔
    Slices f.ledger f.request.time t s z ∧ Wrong f t s n ∧
      ∃ x, cost = some x ∧ Caused f t s x b := by
  constructor
  · intro h
    obtain ⟨p,q,r⟩ := (evaluate_iff ..).mp h
    exact ⟨p,(q n).mp rfl,((r b).mp rfl).2⟩
  · rintro ⟨p,q,x,rfl,h⟩
    unfold evaluate
    rw [(snapshots_iff ..).mpr p]
    dsimp only [Option.map]
    rw [(excess_iff ..).mpr q]
    dsimp only [Option.bind]
    rw [(recover_iff _ _ _ n _ _).mpr h]

theorem parties {f t cost a b} (h : evaluate f t cost = some a)
    (award : a.damages = some b) :
    ∃ n x, a.repeated = some n ∧ cost = some x ∧
      f.request.what.byWhom = f.move.next ∧ f.request.what.against = f.move.debtor ∧
      x.replyTo = f.request ∧ x.gross.responsibleFor = f.request.what.byWhom ∧
      x.gross.victim = f.request.what.against ∧ x.gross.linked = true ∧
      f.request.time.earlier x.gross.atTime = true ∧ x.valued.inside x.gross.atTime t = true ∧
      b.debtor = f.move.next ∧ b.creditor = f.move.debtor ∧ b.source = f.key ∧
      b.key ≠ f.key ∧ b.deal = f.request.deal ∧ b.object = .money x.gross.currency ∧
      0 < b.units ∧ b.units + x.without = x.gross.units := by
  obtain ⟨hist,part,c⟩ := (evaluate_iff ..).mp h
  obtain ⟨⟨n,w⟩,x,hx,reply,_,_,time,dated,cut,_,_,link,_,_,actor,victim,key,k,pos,num,rfl⟩ :=
    (c b).mp award
  obtain ⟨who,whom,_⟩ := boundary w hist.1
  obtain ⟨⟨id,deal,_,_,db,cr,_⟩,_⟩ := w.2.2
  exact ⟨n,x,(part n).mpr w,hx,who,whom,reply,actor.trans cr,victim.trans db,link,time,
    by simp [Moment.inside,dated,cut],cr.trans who,db.trans whom,id.symm,
    fun e => key (e.trans id),deal.symm,rfl,pos,(Nat.add_comm ..).trans num⟩



theorem comparison {f t x a b} (h : evaluate f t (some x) = some a)
    (award : a.damages = some b) :
    f.note = some x.account ∧ x.original = f.ledger.initial.b ∧
    x.account.credited = a.thenState.toHolder + a.thenState.toOthers ∧
    a.thenState.current.b.units + x.account.credited = x.original.units ∧
    ∃ n, a.repeated = some n ∧ a.thenState.current.b.units + n = x.replyTo.what.quantity ∧
      0 < n ∧ n ≤ x.account.credited := by
  obtain ⟨hist,part,c⟩ := (evaluate_iff ..).mp h
  obtain ⟨⟨n,w⟩,y,eq,reply,orig,note,_⟩ := (c b).mp award
  cases eq
  obtain ⟨_,_,_,_,_,pos,le,_⟩ := boundary w hist.1
  obtain ⟨doc,p,_,_,_,_,amount,_⟩ := w.2.2.2.1
  have same := Option.some.inj (p.symm.trans note)
  subst doc
  have sum := (no_duplicate _ _ _ _ _ ((read_iff ..).mpr hist.1)).1
  have row := w.2.2.2.2.2.2.1
  exact ⟨note,orig,amount,by rw [orig,amount,← Nat.add_assoc,sum],
    n,(part n).mpr w,by rw [reply,row],pos,by rw [amount]; exact le⟩

theorem preserved {f t cost a} (h : evaluate f t cost = some a) :
    ∃ ys rows, visible f.ledger.trail t = visible f.ledger.trail f.request.time ++ ys ∧
      History f.ledger.box a.thenState ys a.nowState ∧
      detail f.ledger.box a.thenState ys = some (a.nowState,rows) ∧
      rows.map ReceiptLine.event = movements ys ∧
      a.thenState.current.b.units + a.thenState.toHolder + a.thenState.toOthers =
        f.ledger.initial.b.units ∧
      a.nowState.current.b.units + a.nowState.toHolder + a.nowState.toOthers =
        f.ledger.initial.b.units ∧
      a.nowState.current.b.units + reduced rows = a.thenState.current.b.units ∧
      a.thenState.ineffective + loose rows = a.nowState.ineffective ∧
      reduced rows + loose rows = cash ys :=
  continuation ((evaluate_iff ..).mp h).1

end Dogma.Cession.WrongfulDemand
