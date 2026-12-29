import Dogma.InterestShareLedger
set_option autoImplicit false
namespace Dogma.Cession.InterestShare
open Mail Defence




structure Terms where
  fee : Option Bundle.Satellite := none
  penalty : Option Bundle.Satellite := none

  past : Option Side := none

def fits (m : Move) (w : Bundle.Link) (a : Option Bundle.Satellite) :=
  match a with
  | none => true
  | some x => Bundle.present m x && x.kind==w && x.term.key != m.key

def proper (m : Move) (v : Terms) :=
  fits m .creditInterest v.fee && fits m .lateInterest v.penalty &&
    !(v.fee.any (fun a => v.penalty.any (fun z => a.term.key==z.term.key)))

def Linked (m : Move) (w : Bundle.Link) (a : Option Bundle.Satellite) :=
  ∀ x, a=some x → Bundle.Attached m x ∧ x.kind=w ∧ x.term.key≠m.key

theorem proper_iff (m v) : proper m v=true ↔
    Linked m .creditInterest v.fee ∧ Linked m .lateInterest v.penalty ∧
    ∀ x y, v.fee=some x → v.penalty=some y → x.term.key≠y.term.key := by
  cases h : v.fee <;> cases k : v.penalty <;>
    simp [proper,fits,Linked,h,k,Bundle.present_iff,Option.any,and_assoc]

def clause (v : Terms) : Defence.Kind → Option Bundle.Satellite
  | .interest => v.fee
  | .damagesInterest => v.penalty
  | _ => none

def follows (v : Terms) (k : Defence.Kind) :=
  match clause v k with
  | none => true
  | some x => Bundle.take .together x.term

def Travels (v : Terms) (k : Defence.Kind) :=
  ∀ x, clause v k=some x → Bundle.Default .together x.term

theorem follows_iff (v k) : follows v k=true ↔ Travels v k := by
  cases h : clause v k <;> simp [follows,Travels,h,Bundle.take_iff]

theorem companion (m v k x) (ok : proper m v=true) (e : clause v k=some x) :
    follows v k=true ↔ {x with holder:=m.next} ∈ Bundle.attached .together m [x] := by
  obtain ⟨a,b,_⟩ := (proper_iff ..).mp ok
  have ha : Bundle.Attached m x := by
    cases k with
    | interest => exact (a x e).1
    | damagesInterest => exact (b x e).1
    | _ => cases e
  rw [Bundle.follows]
  simp [follows,e,Bundle.take_iff,ha]




structure Query where
  mode : Defence.Reading
  kind : Defence.Kind
  barrier : Obstacle
  period : Moment
  available : Moment
  learned : Moment
  submitted : Moment
  asOf : Moment
  proved : Bool := true
  earlierGround : Option Moment := none

def Query.ground (q : Query) := q.earlierGround.getD q.period
def delay (f : File) (q : Query) := obstacle f.original q.barrier
def plea (f : File) (q : Query) : Plea :=
  ⟨f.original.b.key,f.original.b.debtor,q.barrier.against,q.ground,
    q.available,q.learned,q.proved⟩



def responsible (f : File) (q : Query) : Side → Bool
  | .kept => q.barrier.against==f.move.old
  | .sold =>
    (q.barrier.against==f.move.old && byCut q.ground (arrivals f.box [f.move] q.submitted)) ||
    (q.barrier.against==f.move.next && seen f.box q.ground f.move)

def Timely (f : File) (g u : Moment) :=
  ∀ l ∈ f.box.letters, Effective f.box.view f.move u l →
    ∀ d, l.reached=some d → g.through d=true

theorem timely_iff (f : File) (g u) :
    byCut g (arrivals f.box [f.move] u)=true ↔ Timely f g u := by
  rw [byCut_iff]
  constructor
  · intro h l j e d k
    exact h d ((arrivals_iff ..).mpr ⟨_,.head _,l,j,e,k⟩)
  · intro h d j
    obtain ⟨m,g',l,i,e,k⟩ := (arrivals_iff ..).mp j
    simp at g'; subst m
    exact h l i e d k

def OnSide (f : File) (q : Query) : Side → Prop
  | .kept => q.barrier.against=f.move.old
  | .sold =>
    (q.barrier.against=f.move.old ∧ Timely f q.ground q.submitted) ∨
    (q.barrier.against=f.move.next ∧ ∃ l ∈ f.box.letters, Effective f.box.view f.move q.ground l)

theorem responsible_iff (f q i) : responsible f q i=true ↔ OnSide f q i := by
  cases i <;> simp [responsible,OnSide,timely_iff,notified]

theorem beforeNotice (f : File) (q : Query) (absent : seen f.box q.submitted f.move=false) :
    Timely f q.ground q.submitted := by
  intro l j e
  have seenIt := (notified ..).mpr ⟨l,j,e⟩
  rw [absent] at seenIt
  contradiction

theorem strictAfter (f : File) (q : Query) (l d) (j : l ∈ f.box.letters)
    (e : Effective f.box.view f.move q.submitted l) (r : l.reached=some d)
    (past : d.earlier q.ground=true) : ¬Timely f q.ground q.submitted := by
  intro h
  have t := h l j e d r
  simp only [Moment.before_iff,Moment.through_iff] at past t
  omega



def blocked (f : File) (q : Query) (i : Side) :=
  responsible f q i && q.ground.through q.period &&
    obstruction (delay f q) q.ground && obstruction (delay f q) q.period

def Prevented (f : File) (q : Query) (i : Side) :=
  OnSide f q i ∧ q.ground.through q.period=true ∧
    Causal (delay f q) q.ground ∧ Causal (delay f q) q.period

theorem blocked_iff (f q i) : blocked f q i=true ↔ Prevented f q i := by
  simp only [blocked,Prevented,Bool.and_eq_true,responsible_iff,obstacle_iff,and_assoc]

theorem twoClocks (f q i) : blocked f q i=true ↔
    OnSide f q i ∧ q.ground.through q.period=true ∧ Causal (delay f q) q.ground ∧
    debtorLate .literal (delay f q) q.period=true ∧
    debtorLate .harmonised (delay f q) q.period=false := by
  rw [blocked_iff,distinction]; rfl

def exempt (f : File) (q : Query) (i : Side) :=
  blocked f q i && Defence.free q.kind (delay f q) q.period

def Exempt (f : File) (q : Query) (i : Side) :=
  Prevented f q i ∧ (delay f q).money=true ∧
    (q.kind=.interest ∨ q.kind=.damagesInterest)

theorem exempt_iff (f q i) : exempt f q i=true ↔ Exempt f q i := by
  rw [exempt,Bool.and_eq_true,blocked_iff,free_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.2.2.2,h.2⟩⟩





def mayPlead (f : File) (s : Share) (v : Terms) (q : Query) (i : Side) :=
  let p := plea f q
  let state := initial f s i
  q.submitted.through q.asOf && q.learned.through q.submitted &&
    match i with
    | .kept => present p state f.move.old q.submitted
    | .sold =>
      (if follows v q.kind then reply q.mode state f.box p f.move.next q.submitted
       else p.against==f.move.old && present p (initial f s .kept) f.move.old q.submitted) ||
      own state f.box p f.move.next q.submitted

def CanPlead (f : File) (s : Share) (v : Terms) (q : Query) (i : Side) :=
  let p := plea f q
  let old := Existing p (initial f s .kept) f.move.old q.submitted
  let new := Existing p (initial f s .sold) f.move.next q.submitted
  q.submitted.through q.asOf=true ∧ q.learned.through q.submitted=true ∧
  match i with
  | .kept => old
  | .sold =>
    ((Travels v q.kind ∧ new ∧ p.against=f.move.old ∧ f.move.old≠f.move.next ∧
      Timely f p.arisen q.submitted ∧
      (q.mode=.basis ∨ Timely f p.available q.submitted)) ∨
     (¬Travels v q.kind ∧ p.against=f.move.old ∧ old)) ∨
    (new ∧ p.against=f.move.next ∧
      ∃ l ∈ f.box.letters, Effective f.box.view f.move p.arisen l)

theorem mayPlead_iff (f s v q i) : mayPlead f s v q i=true ↔ CanPlead f s v q i := by
  have clock (g) : (∀ d ∈ arrivals f.box [f.move] q.submitted, g.through d=true) ↔
      Timely f g q.submitted := by rw [←byCut_iff,timely_iff]
  cases i with
  | kept => simp [mayPlead,CanPlead,present_iff,and_assoc]
  | sold =>
    cases h : follows v q.kind <;>
      simp [mayPlead,CanPlead,←follows_iff,h,reply_iff,present_iff,own_iff,
        initial,clock,show [f.move].getLast? = some f.move from rfl,and_assoc]

def opposed (f : File) (s : Share) (v : Terms) (q : Query) (i : Side) :=
  exempt f q i && mayPlead f s v q i

theorem opposed_iff (f s v q i) : opposed f s v q i=true ↔
    Exempt f q i ∧ CanPlead f s v q i := by
  rw [opposed,Bool.and_eq_true,exempt_iff,mayPlead_iff]



theorem sameRightAfter (b a es z) (h : History b a es z)
    (only : ∀ e ∈ es, paymentOnly e=true) :
    z.current={a.current with b:={a.current.b with units:=z.current.b.units}} := by
  induction h with
  | empty => rfl
  | add s u w x xs step _ ih =>
    have head := only x (.head _)
    have tail := ih (fun y j => only y (.tail _ j))
    cases e : x.what with
    | pass => simp [paymentOnly,e] at head
    | pay d =>
      simp only [Mail.next,e] at step
      split at step
      · contradiction
      split at step
      · contradiction
      cases step
      exact tail

theorem sameTerms (f s) (h : openBook f=some s) :
    s.acquired.terms=f.original.terms ∧ s.acquired.b.key=f.original.b.key ∧
    s.acquired.b.debtor=f.original.b.debtor ∧ Foreign.cashBond s.acquired.b=true ∧
    s.prior.b.key=f.original.b.key ∧ s.prior.b.debtor=f.original.b.debtor := by
  obtain ⟨_,only,a,r,e,t⟩ := (openBook_iff ..).mp h
  obtain rfl := (split_iff ..).mpr ((title_iff _ _ e _).mp t)
  have base := sameRightAfter _ _ _ _ ((Mail.checked ..).mp r).2
    (fun y j => only y (List.mem_filter.mp j).1)
  have cash : Foreign.cashBond a.current.b=true := (Foreign.cashBond_iff ..).mpr ⟨e.1,e.2.1⟩
  refine ⟨?_,?_,?_,cash,?_,?_⟩ <;> rw [base] <;> rfl



theorem asResponse (f s v q) (h : openBook f=some s)
    (old : q.barrier.against=f.move.old) (g : q.ground=q.period)
    (proved : q.proved=true) (followsRight : follows v q.kind=true) :
    opposed f s v q .sold=true ↔
      response q.mode (initial f s .sold) f.box q.kind (delay f q)
        q.period q.available q.learned q.submitted q.asOf=true := by
  obtain ⟨_,who,diff,_⟩ := opening f s h
  obtain ⟨terms,_,_,cash,_⟩ := sameTerms f s h
  have self : q.period.through q.period=true := by simp [Moment.through]
  have note : (initial f s .sold).current.b.creditor=f.move.next := who
  have same : (delay f q).due = (initial f s .sold).current.terms.due :=
    congrArg (fun a => a.due) terms.symm
  have p : (⟨(delay f q).key,(delay f q).debtor,(delay f q).creditor,q.period,
      q.available,q.learned,true⟩ : Plea)=plea f q := by simp [plea,g,proved,delay,obstacle]
  have noReturn : returned .notified q.mode (initial f s .sold) f.box (plea f q)
      f.move.next q.submitted=false := by simp [returned,plea,old,diff]
  have noCarry : carried .notified q.mode (initial f s .sold) f.box (plea f q)
      f.move.next q.submitted=false := by simp [carried,initial,along]
  have noOwn : own (initial f s .sold) f.box (plea f q) f.move.next q.submitted=false := by
    simp [own,plea,old,diff]
  have followsCut (u : reply q.mode (initial f s .sold) f.box (plea f q)
      f.move.next q.submitted=true) :
      responsible f q .sold=true := by
    apply (responsible_iff ..).mpr
    exact Or.inl ⟨old,(timely_iff ..).mp ((byCut_iff ..).mpr ((reply_iff ..).mp u).2.2.2.1)⟩
  have need (u : Defence.free q.kind (delay f q) q.period=true) :
      obstruction (delay f q) q.period=true := (obstacle_iff ..).mpr ((free_iff ..).mp u).1
  have sameCash : Foreign.cashBond (initial f s .sold).current.b=true := cash
  simp only [opposed,exempt,blocked,g,self,mayPlead,followsRight,if_true,noOwn,
    response,same,note,p,sameCash,beq_self_eq_true,Bool.and_true,Bool.or_false,
    Bool.and_eq_true,raised_iff,noReturn,noCarry,Bool.false_eq_true,or_false]
  constructor
  · rintro ⟨⟨_,free'⟩,rest⟩
    exact ⟨free',rest.1.1,rest.1.2,rest.2⟩
  · rintro ⟨free',u,l,r⟩
    exact ⟨⟨⟨⟨followsCut r,need free'⟩,need free'⟩,free'⟩,⟨u,l⟩,r⟩




theorem replayFull (f s t b) (h : openBook f=some s) (one : Single f)
    (full : s.prior.b.units=0) (atTime : At f s t b) :
    ∃ u, review f.original f.box t (record f)=some u ∧ u.current.b.units=b.total ∧
      (∀ x, obstacle u.current x=obstacle f.original x) ∧
      (f.move.date.through t=true → u.first=f.move.old ∧ u.history=[f.move] ∧
        u.current={s.acquired with b:={s.acquired.b with units:=b.total}}) := by
  have shape := sameTerms f s h
  have sep := ((openBook_iff ..).mp h).1
  have ok := (Trace.ordered_iff ..).mpr (Trace.ordered_subset sep (fun e => e.time.through t))
  have pay := ((openBook_iff ..).mp h).2.1
  have keep := (paymentsBound _ _ _ _ atTime).1
  have at' := atTime
  obtain ⟨a,k,n,r,hk,hn,i,j,w,_⟩ := at'
  have pre := ((Mail.checked ..).mp r)
  have only : ∀ y ∈ f.earlier.filter (fun e => e.time.through t), paymentOnly y=true := fun y j => pay y (List.mem_filter.mp j).1
  have stable := sameRightAfter _ _ _ _ pre.2 only
  unfold review
  rw [if_pos ok,cutRecord _ _ _ h one,replayAppend,(run_iff ..).mpr pre.2,Option.some_bind]
  cases ht : f.move.date.through t with
  | false =>
    have early : t.through f.move.date=true := by
      rw [←Bool.not_eq_true,Moment.through_iff] at ht
      rw [Moment.through_iff]; omega
    obtain ⟨_,eq2⟩ := beforeMove _ _ _ _ h atTime early
    refine ⟨a,rfl,by unfold Base.total; omega,?_,by simp⟩
    intro x
    rw [stable];rfl
  | true =>
    have gone := afterMove _ _ _ _ h atTime ht
    have total : b.total=n.current.b.units := by unfold Base.total; omega
    obtain ⟨_,_,z,rz,e,title⟩ := (openBook_iff ..).mp h
    have az : a=z := by
      unfold review at r
      rw [priorCut f s t h ht] at r
      exact Option.some.inj (r.symm.trans rz)
    subst z
    have origin := noTransfers _ _ _ _ pre.2 only
    have creditor : a.first=f.move.old := by
      have eq := e.2.2.1.2.2.2.1
      rw [stable] at eq
      exact origin.1.trans eq
    let u := {a with current:=s.acquired,history:=a.history++[f.move]}
    have step : Mail.next f.box a (passItem f)=some u := by
      have deal := e.2.2.1.1
      have change := ((Votes.title_iff ..).mp title).2.2
      have tr := (step_iff a f.move (.agreement f.bargain) true u).mpr ⟨s,change,full,rfl⟩
      simp [passItem,Mail.next,deal,tr]
    obtain ⟨z,r',same⟩ := reproduce _ _ _ _ hn (onlyLater f t .sold) u
      ⟨rfl,creditor.symm,by simp [u,origin.2,beginAt,initial]⟩
    have nz := noTransfers _ _ _ _ hn (onlyLater f t .sold)
    have nu := sameRightAfter _ _ _ _ hn (onlyLater f t .sold)
    have right : z.current={s.acquired with b:={s.acquired.b with units:=b.total}} := by
      rw [total];exact same.1.symm.trans nu
    refine ⟨z,?_,congrArg (fun y => y.b.units) right,?_,fun _ =>
      ⟨same.2.1.symm.trans nz.1,same.2.2.symm.trans nz.2,right⟩⟩
    · simp [run,step,r']
    · intro x
      have money : Foreign.cashBond f.original.b=true := by
        have g := (cleared_iff ..).mpr e
        rw [stable] at g
        exact ((Bool.and_eq_true ..).mp g).1
      rw [right]
      change obstacle s.acquired x=_
      simp only [obstacle,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1,money]

end Dogma.Cession.InterestShare
