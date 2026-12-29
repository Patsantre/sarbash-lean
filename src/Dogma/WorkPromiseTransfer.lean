import Dogma.WorkPromisePayment




set_option autoImplicit false
namespace Dogma.Personal.WorkPromise
open Promise Routes.Tape Routes.Choice.Path

structure Rules where
  kind : Cession.Kind := .ordinary
  limits : Replacement.Limits := {}
  reading : Exceptions.Reading := .literal
  clauses : List Exceptions.Clause := []

structure Result where
  request : Suit
  balance : Balance
  cause : Cession.Basis
  share : Cession.Share
  deriving Repr, DecidableEq


def right (h : Claim) (g : Rules) : Cession.Right :=
  ⟨(Marked.money h.debt).principal,g.kind,h.terms⟩

def move (c : Cover) (h : Claim) (p : Payment) : Cession.Move :=
  let b := h.debt.principal
  ⟨c.guaranty.id,b.deal,b.key,b.debtor,b.creditor,c.guaranty.surety,p.event.time⟩

def allow (c : Cover) (h : Claim) (g : Rules) (n : Nat) :=
  g.kind == .ordinary &&
  Exceptions.retains g.reading c.guaranty .title g.clauses == some true &&
  SecurityInKind.unchanged g.limits (right h g) n



def evaluate (c : Cover) (h : Claim) (p : Payment) (g : Rules) (t : Moment) :
    Option Result := do
  let q ← ask c h
  let w ← book c h p t
  let n := h.debt.due - w.debt.face
  if allow c h g n then
    some ⟨q,w,.expense p.funding (Transfer.Single.record h.debt p.event n),
      Cession.splitAt (right h g) (move c h p) n⟩
  else none


def damages (h : Claim) : Cession.Right :=
  ⟨{h.debt.file.debt with conduct := .doAct, object := .money h.debt.currency, units := h.debt.due},
    .ordinary,h.terms⟩

def Allowed (c : Cover) (h : Claim) (g : Rules) (n : Nat) :=
  g.kind = .ordinary ∧
  Exceptions.unclear g.reading c.guaranty .title g.clauses = false ∧
  Exceptions.flagged g.reading c.guaranty .title g.clauses true = false ∧
  SecurityInKind.Unchanged g.limits (damages h) n



def Entitled (c : Cover) (h : Claim) (p : Payment) (g : Rules) (t : Moment) (z : Result) :=
  Requested c h z.request ∧ Paid c h p t ∧ Accounted c h p z.balance ∧
  Allowed c h g (credited c h p) ∧
  z.cause = .expense (.surety h.debt.file.debt c.guaranty.surety)
    ⟨c.guaranty.id,{p.event with what:={p.event.what with forKey:=h.debt.file.debt.key}},
      credited c h p⟩ ∧
  Cession.Split (damages h) (move c h p) (credited c h p) z.share

theorem monetary {c h q} (a : ask c h = some q) {g : Rules} (k : g.kind = .ordinary) :
    right h g = damages h := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,part,_⟩,_⟩ := prior a
  simp [right,Marked.money,part,damages,k,(oneOrigin a).2.1]

theorem allow_iff {c h q} (a : ask c h = some q) (g n) :
    allow c h g n = true ↔ Allowed c h g n := by
  simp only [allow,Bool.and_eq_true,beq_iff_eq,Exceptions.resolved,
    SecurityInKind.unchanged_iff,Allowed]
  constructor
  · rintro ⟨⟨k,u,_,f⟩,r⟩
    rw [monetary a k] at r
    exact ⟨k,u,f,r⟩
  rintro ⟨k,u,f,r⟩
  rw [monetary a k]
  exact ⟨⟨k,u,.inl f,f⟩,r⟩

theorem evaluate_iff (c h p g t z) :
    evaluate c h p g t = some z ↔ Entitled c h p g t z := by
  simp only [evaluate,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨q,a,w,b,yes⟩
    obtain ⟨pay,acc⟩ := (book_iff a ..).mp b
    have size : h.debt.due - w.debt.face = credited c h p := by
      rw [←acc.1,Nat.add_sub_cancel_left]
    rw [size] at yes
    split at yes
    · rename_i u
      have r := (allow_iff a ..).mp u
      cases yes
      refine ⟨(ask_iff ..).mp a,pay,acc,r,?_,?_⟩
      · simp only [Transfer.Single.record,pay.2.1,(oneOrigin a).2.1,
          pay.2.2.2.2.2.2.1]
      · rw [←Cession.split_iff,←monetary a r.1]
    · cases yes
  · rintro ⟨request,pay,acc,r,cause,shares⟩
    have a := (ask_iff ..).mpr request
    refine ⟨z.request,a,z.balance,(book_iff a ..).mpr ⟨pay,acc⟩,?_⟩
    have size : h.debt.due - z.balance.debt.face = credited c h p := by
      rw [←acc.1,Nat.add_sub_cancel_left]
    rw [size,if_pos ((allow_iff a ..).mpr r),monetary a r.1,
      (Cession.split_iff ..).mpr shares]
    simp only [Transfer.Single.record,pay.2.1,(oneOrigin a).2.1,
      pay.2.2.2.2.2.2.1,←cause]


def Facts (c : Cover) (h : Claim) (p : Payment) (g : Rules) (t : Moment) :=
  Origin c h ∧ Within c h.debt h.cut ∧ 0 < ceiling c h ∧
    Paid c h p t ∧ Allowed c h g (credited c h p)

theorem possible_iff (c h p g t) :
    (∃ z, evaluate c h p g t = some z) ↔ Facts c h p g t := by
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨⟨o,w,n,_⟩,payment,_,allowed,_⟩ := (evaluate_iff ..).mp ok
    exact ⟨o,w,n,payment,allowed⟩
  rintro ⟨o,w,pos,payment,allowed⟩
  let n := credited c h p
  have a : n ≤ ceiling c h := Nat.min_le_left ..
  have b : n ≤ h.debt.due := Nat.le_trans a (Nat.min_le_left ..)
  have d : n ≤ p.event.what.units := Nat.min_le_right ..
  let totals : Balance := ⟨⟨h.debt.due-n,ceiling c h-n⟩,0,p.event.what.units-n⟩
  have countedHere : Accounted c h p totals :=
    ⟨Nat.sub_add_cancel b,Nat.sub_add_cancel a,rfl,Nat.sub_add_cancel d⟩
  refine ⟨⟨_,totals,_,Cession.splitAt (damages h) (move c h p) n⟩,
    (evaluate_iff ..).mpr ⟨⟨o,w,pos,rfl⟩,payment,countedHere,allowed,rfl,?_⟩⟩
  exact (Cession.split_iff ..).mp rfl

theorem denied_iff (c h p g t) :
    evaluate c h p g t = none ↔ ¬ Facts c h p g t := by
  rw [←possible_iff]
  cases evaluate c h p g t <;> simp

theorem active {c h p g t z} (ok : evaluate c h p g t = some z) :
    ask c h = some z.request ∧ Founded c.guaranty ∧
    c.guaranty.covers .damages = true ∧
    c.signed.through h.cut = true ∧ c.guaranty.effectiveFrom ≤ h.cut.day ∧
    c.guaranty.activeOn h.cut.day = true ∧ h.cut.earlier p.event.time = true ∧
    c.guaranty.effectiveFrom ≤ p.event.time.day ∧
    c.guaranty.activeOn p.event.time.day = true ∧ p.event.time.through t = true := by
  obtain ⟨req,⟨time,_,_,_,order,live,_⟩,_⟩ := (evaluate_iff ..).mp ok
  obtain ⟨fo,_,s,_,ef,_,a,b,_⟩ := req.2.1
  obtain ⟨_,_,_,_,_,_,_,_,part,_⟩ := req.1
  rw [part] at b
  refine ⟨(ask_iff ..).mpr req,fo,b,s,ef,a,order,?_,live,time⟩
  rw [Moment.before_iff] at order
  omega

theorem extent {c h p g t z} (ok : evaluate c h p g t = some z) :
    0 < z.share.acquired.b.units ∧
    z.share.acquired.b.units = min z.request.qty p.event.what.units ∧
    z.share.acquired.b.units + z.share.prior.b.units = h.debt.due ∧
    z.share.prior.b.units = z.balance.debt.face ∧
    z.share.acquired.b.units + z.balance.debt.free = z.request.qty ∧
    z.share.acquired.b.units + z.balance.excessP = p.event.what.units ∧
    ∀ lim, c.guaranty.totalPaymentLimit = some lim →
      c.spent + z.share.acquired.b.units ≤ lim := by
  obtain ⟨⟨_,_,pos,q⟩,⟨_,_,_,_,_,_,_,_,_,_,paid⟩,⟨a,b,_,d⟩,_,_,prev,next,_⟩ :=
    (evaluate_iff ..).mp ok
  rw [prev,next,q]
  simp only [damages,credited] at a b d ⊢
  refine ⟨Nat.lt_min.mpr ⟨pos,paid⟩,trivial,by omega,by omega,by omega,by omega,?_⟩
  intro lim e
  simp only [ceiling,e,Option.map,Option.getD] at pos ⊢
  omega



theorem identity {c h p g t z} (ok : evaluate c h p g t = some z) :
    individual c.guaranty c.words c.catalogue = some h.debt.file.debt ∧
    p.event.what.recipient = h.debt.file.debt.creditor ∧
    p.event.what.giver = z.share.acquired.b.creditor ∧
    z.share.prior.b.creditor = h.debt.file.debt.creditor ∧
    z.share.acquired.b = {h.debt.file.debt with
      creditor := c.guaranty.surety, object := .money h.debt.currency, units := credited c h p} ∧
    z.share.acquired.terms = h.terms ∧ z.share.source = c.guaranty.id ∧
    z.share.atDate = p.event.time ∧
    h.debt.file.debt.object ≠ z.share.acquired.b.object ∧
    ∃ r, z.cause = .expense (.surety h.debt.file.debt c.guaranty.surety) r ∧
      r.basis = c.guaranty.id ∧ r.attributed = z.share.acquired.b.units ∧
      Transfer.Single.original r = p.event := by
  obtain ⟨req,⟨_,_,_,_,_,_,id,giver,addr,_⟩,_,_,cause,prev,next,src,date⟩ :=
    (evaluate_iff ..).mp ok
  obtain ⟨ref,eq,_,k,⟨j,obj⟩,_⟩ := oneOrigin ((ask_iff ..).mpr req)
  obtain ⟨_,_,_,_,_,act,_⟩ := req.1
  rw [eq] at ref k obj act
  rw [prev,next]
  refine ⟨ref,addr.trans k.symm,giver,rfl,?_,rfl,src,date,?_,_,cause,rfl,rfl,?_⟩
  · simp only [damages,move,act]
  · simp [damages,obj]
  · simp only [Transfer.Single.original,←id]



theorem oldRejects (f : Transfer.Fund) (j : Key) (work : f.secured.object = .work j)
    (t : Moment) :
    Transfer.result f t = none ∧
    ∀ r x u xs, Papers.convey r f x u xs t = none := by
  have no : Transfer.result f t = none := by
    cases h : Transfer.result f t with
    | none => rfl
    | some z =>
      have same := congrArg Bond.object (Transfer.fixedInstrument f t z h).1
      obtain ⟨k,_,money,_⟩ := Transfer.moneyPaid f t z h
      have impossible : Object.work j = .money k := work.symm.trans (same.trans money)
      cases impossible
  refine ⟨no,?_⟩
  intro r x u xs
  simp [Papers.convey,no]



theorem oldSingle {c h q} (a : ask c h = some q) (e t) :
    Transfer.Single.process c h.debt h.terms h.cut t e = none := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,part,_⟩,_⟩ := prior a
  cases act : Transfer.Single.process c h.debt h.terms h.cut t e with
  | none => rfl
  | some v =>
    obtain ⟨w,z⟩ := v
    obtain ⟨_,tape,_⟩ := (Transfer.Single.trace ..).mp act
    obtain ⟨_,_,_,capital,_⟩ := (permitted ..).mp tape
    rw [part] at capital
    contradiction




theorem oldEvent {c h p g t z} (ok : evaluate c h p g t = some z) :
    Cession.inspect (damages h) (move c h p) t = .pass ∧
    Cession.Support (move c h p) p.funding ∧
    (∃ r, z.cause = .expense p.funding r ∧ Cession.Paid (damages h) (move c h p) r ∧
      ¬ Cession.Suitable (damages h).b r p.funding) ∧
    Cession.change (damages h) ⟨move c h p,z.cause,some p.event.time⟩ t true = none := by
  obtain ⟨req,⟨time,ground,_,deal,_,_,_,giver,addr,cash,_⟩,_,_,cause,_⟩ :=
    (evaluate_iff ..).mp ok
  obtain ⟨_,eq,d,k,⟨j,obj⟩,_⟩ := oneOrigin ((ask_iff ..).mpr req)
  obtain ⟨dp,kp,kd,_⟩ := req.2.1.1
  obtain ⟨pos,_,sum,_⟩ := extent ok
  obtain ⟨r,src,_,_,_⟩ := (identity ok).2.2.2.2.2.2.2.2.2
  rw [ground,eq]
  rw [eq] at obj d k deal
  have incompatible (s : Cession.Receipt) : ¬ Cession.Suitable (damages h).b s
      (.surety h.debt.file.debt c.guaranty.surety) := by
    intro valid
    have same := congrArg Bond.object valid.2
    have falseEq : Object.work j = .money h.debt.currency := obj.symm.trans same
    cases falseEq
  have creditedPos : 0 < credited c h p := by
    have x := (identity ok).2.2.2.2.1
    rw [x] at pos
    exact pos
  refine ⟨(Cession.pass_iff ..).mpr ⟨time,?_,by change 0 < h.debt.due; omega,rfl⟩,
    ⟨by simp [move,eq],rfl,by simp only [move,eq,d]; exact Ne.symm dp⟩,?_,?_⟩
  · simp only [Cession.Matches,damages,move,eq,d,k]
    exact ⟨trivial,trivial,trivial,trivial,kp,dp,kd⟩
  · refine ⟨_,cause,⟨rfl,rfl,deal,rfl,giver,addr.trans (k.symm.trans (congrArg Bond.creditor eq.symm)),cash,creditedPos,
      Nat.min_le_right ..⟩,incompatible _⟩
  · cases z' : Cession.change (damages h) ⟨move c h p,z.cause,some p.event.time⟩ t true with
    | none => rfl
    | some s =>
      rw [src] at z'
      have bad := ((Cession.change_iff ..).mp z').2.2.2.2.2.1
      exact False.elim (incompatible r bad.2.2)




def compareOld (c : Cover) (h : Claim) (p : Payment) (g : Rules) (t : Moment) (b : Bond) :=
  let f : Transfer.Fund :=
    ⟨c.guaranty,c.guaranty.activeOn p.event.time.day,damages h,move c h p,
      Transfer.Single.record h.debt p.event (credited c h p),c.spent,b⟩
  Papers.convey g.reading f ⟨0,0,0,h.debt.due,0⟩ ⟨0,0,0,credited c h p,0⟩ g.clauses t

theorem compareOld_iff {c h p g t z} (ok : evaluate c h p g t = some z) (b u) :
    compareOld c h p g t b = some u ↔
      {b with units:=h.debt.due} = (damages h).b ∧ u = Transfer.Comparison.effect z.share := by
  obtain ⟨req,⟨_,_,_,deal,_,_,key,giver,addr,object,paid⟩,_,⟨_,clear,flag,_⟩,_,sp⟩ :=
    (evaluate_iff ..).mp ok
  obtain ⟨a,fo,cov,_,_,_,_,eff,live,_⟩ := active ok
  obtain ⟨_,_,d,k,_⟩ := oneOrigin a
  obtain ⟨_,_,_,_,_,_,_,_,_,deb,cre,scope⟩ := req.2.1
  obtain ⟨time,ident,pos,ord⟩ := (Cession.pass_iff ..).mp (oldEvent ok).1
  have m : Transfer.Pecuniary (damages h).b := ⟨rfl,_,rfl⟩
  have small : credited c h p ≤ h.debt.due :=
    Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..)
  have same : Transfer.Comparison.effect z.share =
      ⟨h.debt.due - credited c h p,
       {(damages h).b with creditor:=c.guaranty.surety,units:=credited c h p},
       h.terms,p.event.time⟩ := by
    rw [←(Cession.split_iff ..).mpr sp]
    rfl
  unfold compareOld
  rw [Papers.convey_iff]
  have made : Transfer.made
      ⟨c.guaranty,c.guaranty.activeOn p.event.time.day,damages h,move c h p,
        Transfer.Single.record h.debt p.event (credited c h p),c.spent,b⟩ =
      Transfer.Comparison.effect z.share := by
    rw [same]
    simp only [Transfer.made,Cession.count,Transfer.basis,Transfer.Single.record,
      damages,move,Nat.min_eq_right small]
  constructor
  · rintro ⟨_,_,law,hu⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sameBond⟩ := law
    exact ⟨sameBond,hu.symm.trans made⟩
  rintro ⟨id,rfl⟩
  refine ⟨(Papers.bound_iff ..).mpr ?_,(Exceptions.resolved ..).mpr ⟨clear,.inl flag,flag⟩,
    ⟨fo,(selected ..).mpr ⟨deb,cre,scope⟩,live,rfl,eff,live,time,ident,pos,ord,
      ⟨ident.2.1,rfl,by change c.guaranty.surety ≠ h.debt.principal.debtor
                        rw [d]; exact Ne.symm fo.1⟩,
      ⟨key,rfl,deal.trans ident.1.symm,ident.2.1.symm,giver,addr.trans k.symm,object,
        Nat.lt_min.mpr ⟨req.2.2.1,paid⟩,Nat.min_le_right ..⟩,
      Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..),small,m,id⟩,made⟩
  refine ⟨m,object,by simp [damages],by simp [Papers.Parts.total,Transfer.Single.record],Nat.zero_le _,
    Nat.zero_le _,Nat.zero_le _,?_,Nat.zero_le _⟩
  simpa [Volume.slice,cov,Volume.net] using small

end Dogma.Personal.WorkPromise
