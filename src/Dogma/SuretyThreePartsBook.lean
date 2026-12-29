import Dogma.SuretyThreeParts




set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts

open Promise.Portfolio

structure Input where
  credit : Credit
  bill : Articles.Bill
  cap : Nat
  breach : Moment
  special : Evidence

def Input.old (a : Input) := PrincipalCap.Book.file a.credit a.bill a.breach

structure Facts (a : Input) : Prop where
  book : Articles.ready a.credit a.cap [a.bill] = true
  openAt : Articles.opened a.credit a.bill = true
  agreement : a.bill.file.debt.basis = .agreement
  regular : a.special = .no
  noPenalty : a.bill.gross.clause = 0
  noCosts : a.bill.gross.suitCosts = 0
  priorOnly : ∀ r ∈ a.credit.journal, r.time.through a.credit.cut = true
  valid : PrincipalCap.Qualified a.old

def ready (a : Input) :=
  Articles.ready a.credit a.cap [a.bill] && Articles.opened a.credit a.bill &&
  a.bill.file.debt.basis == .agreement && a.special == .no &&
  a.bill.gross.clause == 0 && a.bill.gross.suitCosts == 0 &&
  a.credit.journal.all (fun r => r.time.through a.credit.cut) &&
  PrincipalCap.qualify a.old

theorem ready_iff (a) : ready a = true ↔ Facts a := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,PrincipalCap.qualify_iff,and_assoc]
  exact ⟨fun ⟨b,o,e,r,p,c,j,v⟩ => ⟨b,o,e,r,p,c,j,v⟩,
    fun ⟨b,o,e,r,p,c,j,v⟩ => ⟨b,o,e,r,p,c,j,v⟩⟩

def opening (a : Input) : Window :=
  let d := Articles.left a.credit a.bill
  let cover := a.credit.deed.covers
  ⟨⟨d .principal,d .interest,d .damages⟩,
    ⟨if cover .principal then d .principal else 0,
     if cover .interest then d .interest else 0,
     if cover .damages then d .damages else 0⟩,free a.credit a.cap⟩

theorem linesAt (a) : (opening a).WholeLines := by
  simp only [opening,Window.WholeLines]
  repeat' first | apply And.intro | (split <;> simp)

theorem validAt (a) : (opening a).Valid := by
  have h := linesAt a
  unfold Window.WholeLines at h
  unfold Window.Valid Sum3.Under
  omega

theorem Facts.terms {a} (h : Facts a) :
    a.credit.deed.totalPaymentLimit = some a.cap ∧ paid a.credit ≤ a.cap := by
  have u := ((Articles.eligibleBook ..).mp h.book).1
  simp only [admitted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at u
  obtain ⟨_,_,_,_,cap,_,_,_,le,_⟩ := u
  exact ⟨cap,le⟩

theorem Facts.consistent {a} (h : Facts a) : Articles.consistent a.credit a.bill = true :=
  ((Articles.eligibleBook ..).mp h.book).2.2 a.bill (by simp)

theorem Facts.checked {a} (h : Facts a) : a.credit.deed.check = .ok () := by
  apply (founded _).mpr
  rcases h.valid.1.2.2.2.2.2.2.2.2.2.2 with e|e
  · exact (h.valid.2.1 e).1
  exact (h.valid.2.2 e).1



theorem fields {a} (h : Facts a) :
    Articles.fields a.credit [a.bill] = (opening a).exposed.vector := by
  have p : Articles.left a.credit a.bill .penalty = 0 := by
    simp [Articles.left,Volume.net,h.noPenalty]
  have c : Articles.left a.credit a.bill .courtCosts = 0 := by
    simp [Articles.left,Volume.net,h.noCosts]
  simp [Articles.fields,Articles.items,Articles.parts,
    Articles.shown _ _ _ h.consistent h.checked,h.openAt,p,c,opening,Sum3.vector]

theorem articles_iff {a} (h : Facts a) (x : Sum3) :
    Articles.accept a.credit a.cap [a.bill] x.vector = true ↔
      x.Under (opening a).exposed ∧ x.amount = (opening a).secured := by
  rw [← Window.maximal_iff]
  simp only [Articles.accept,h.book,Bool.true_and,fields h]
  rfl

theorem maximum_eq {a} (h : Facts a) :
    Articles.maximum a.credit a.cap [a.bill] = some (opening a).secured := by
  simp only [Articles.maximum,h.book,if_true,fields h,Sum3.size]
  rfl

theorem partial_iff {a} (h : Facts a) (x : Sum3) :
    (opening a).ask .surety x = true ↔ 0 < x.amount ∧
      ∃ y : Sum3, Articles.accept a.credit a.cap [a.bill] y.vector = true ∧ x.Under y := by
  simp only [Window.ask,Bool.and_eq_true,decide_eq_true_eq,Window.complete (validAt a),
    Window.maximal_iff,articles_iff h]




def bond (a : Input) (s : Side) : Bond :=
  {title a.old.columns s with units := (opening a).maximum s}

def titles (a : Input) : Option (Bond × Bond) :=
  if ready a then some (bond a .debtor,bond a .surety) else none

theorem titles_iff (a : Input) (d p : Bond) : titles a = some (d,p) ↔
    Facts a ∧
    d = {a.bill.file.debt with units := (opening a).due.amount} ∧
    p = ⟨a.credit.deed.id,a.bill.file.debt.deal,a.credit.deed.id,.accessory,
      a.credit.deed.surety,a.credit.deed.creditor,.doAct,.money a.credit.currency,
      min (a.cap - paid a.credit) (opening a).exposed.amount⟩ := by
  cases g : ready a <;> simp [titles,←ready_iff,g,eq_comm]
  <;> rfl

theorem own {a} (h : Facts a) :
    (bond a .debtor).key ≠ (bond a .surety).key ∧
    (bond a .debtor).debtor ≠ (bond a .surety).debtor ∧
    (bond a .debtor).basis = .agreement ∧ (bond a .surety).basis = .accessory ∧
    (bond a .surety).source = a.credit.deed.id ∧
    ∀ s, Owes (bond a s) (bond a s).debtor a.bill.file.debt.creditor
      .doAct (.money a.credit.currency) ((opening a).maximum s) := by
  obtain ⟨k,d,c,b,u⟩ := PrincipalCap.titles h.valid
  refine ⟨k,d,h.agreement,b,rfl,?_⟩
  intro s
  refine ⟨rfl,?_,(u s).2,(u s).1,rfl⟩
  cases s
  · rfl
  exact c.symm

theorem own_iff {a} (h : Facts a) (s n) :
    (bond a s).matches ⟨a.bill.file.debt.creditor,(bond a s).debtor,
      .doAct,.money a.credit.currency,n⟩ = true ↔ n = (opening a).maximum s := by
  rw [demand_iff]
  exact ⟨fun k => k.2.2.2.2.symm,fun e => e.symm ▸ (own h).2.2.2.2.2 s⟩

theorem balanceAt {a} (h : Facts a) :
    let u := Articles.applied a.credit a.bill
    let v := (opening a).due
    u .principal + v.price = a.bill.gross.price ∧
    u .interest + v.interest = a.bill.gross.interest ∧
    u .damages + v.damages = a.bill.gross.provenLoss := by
  refine ⟨Articles.balance _ _ h.consistent .principal,Articles.balance _ _ h.consistent .interest,?_⟩
  simpa [Volume.net,h.noPenalty,opening] using Articles.balance _ _ h.consistent .damages


def Sum3.pair (x : Sum3) : Parts := ⟨x.price,x.damages⟩
def liftPair (x : Parts) : Sum3 := ⟨x.capital,0,x.interest⟩
def Window.project (v : Window) : PrincipalCap.Window := ⟨v.due.pair,v.exposed.pair,v.free⟩
def pool : PrincipalCap.Rules := ⟨.pool,.documented,.documented⟩

theorem projectAsk {v : Window} (h : v.Valid) (s x) :
    v.ask s (liftPair x) = v.project.ask s x := by
  apply Bool.eq_iff_iff.mpr
  rw [Window.ask_iff,PrincipalCap.ask_iff]
  cases s <;> simp [Window.Right,PrincipalCap.Right,Window.project,liftPair,Sum3.pair,
    Window.Valid,Sum3.Under,PrincipalCap.under,Sum3.amount,Parts.total] at h ⊢ <;> omega

theorem projectCollect (v : Window) (x y) :
    v.collect (liftPair x) (liftPair y) = v.project.collect x y := by
  apply Bool.eq_iff_iff.mpr
  rw [Window.collect_iff,PrincipalCap.collect_iff]
  simp [Window.project,liftPair,Sum3.pair,Sum3.Under,PrincipalCap.under,Sum3.amount,Parts.total]

theorem oldView {a} (h : Facts a) :
    PrincipalCap.view a.old pool (beginAt a.old.columns) = (opening a).project := by
  simp [PrincipalCap.view,PrincipalCap.portion,pool,Scope.keep,Scope.main,Scope.more,
    PrincipalCap.budget,Input.old,PrincipalCap.Book.file,setup,h.terms.1,Articles.pick,
    File.columns,credited,applied,Case.due,Parts.total,beginAt,startAt,left,
    Window.project,opening,Sum3.pair,free]

theorem oldStart {a} (h : Facts a) :
    PrincipalCap.calculate a.old pool a.credit.cut [] =
      some (PrincipalCap.report a.old pool (beginAt a.old.columns)) := by
  have ok : PrincipalCap.Agreed a.old pool := by
    refine ⟨?_,by simp [pool]⟩
    intro n e
    change a.credit.deed.totalPaymentLimit = some n at e
    rw [h.terms.1,Option.some.injEq] at e
    exact e ▸ h.terms.2
  have atCut : a.credit.cut.through a.credit.cut = true := by
    simp [Moment.through]
  have active : a.credit.deed.activeOn a.credit.cut.day = true :=
    (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp h.openAt).1).2
  apply (PrincipalCap.calculate_iff ..).mpr
  exact ⟨_,⟨⟨h.valid,ok,atCut,active,.nil,.nil,by simp [lines,seen],by simp [seen],
    by simp [lines,seen]⟩,.nil _⟩,rfl⟩

theorem oldAsk {a} (h : Facts a) (s x) :
    PrincipalCap.ask a.old pool a.credit.cut [] s x =
      some ((opening a).ask s (liftPair x)) := by
  rw [PrincipalCap.ask,oldStart h,projectAsk (validAt a)]
  change some ((PrincipalCap.view a.old pool (beginAt a.old.columns)).ask s x) = _
  rw [oldView h]

theorem missing {a} (h : Facts a) :
    (PrincipalCap.calculate a.old pool a.credit.cut []).map
      (fun r => r.jointLimit + Articles.left a.credit a.bill .interest) =
        some (bond a .debtor).units := by
  rw [oldStart h]
  change some ((PrincipalCap.view a.old pool (beginAt a.old.columns)).due.total +
    Articles.left a.credit a.bill .interest) = _
  simp only [oldView h,
    Window.project,bond,Window.maximum,opening,Sum3.pair,Parts.total,Sum3.amount,Option.some.injEq]
  omega

end Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts
