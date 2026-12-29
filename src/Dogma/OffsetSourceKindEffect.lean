import Dogma.OffsetSourceKind
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Plural.Against.SourceKind
open Passive Timeline



def Conditions (q : Inquiry) (k : Moment) :=
  let d := paired q
  Offset.Identified d ∧ Offset.Direction .listed d ∧
  d.active.b.object=d.passive.b.object ∧
  ((∃ c,d.active.b.object=.money c) ∨
    (∃ i,d.active.b.object=.thing i) ∧ d.active.fungible=true ∧ d.passive.fungible=true) ∧
  q.a.said.time.through k=true ∧ k.through q.t=true ∧ Offset.Clear {expiry:=q.rule} d k

def extent (q : Inquiry) := min (prior q).due
  (min q.a.said.what.amount (q.a.price.b.units-feePaid q.a q.t (q.es.filter (earlier q.a))))

def Effect (x : Input) (k : Moment) (n : Nat) :=
  Known x ∧ x.q.a.said.what.received=some k ∧ Conditions x.q k ∧
    0<n ∧ n=extent x.q


def occurred (x : Input) : Option (Moment × Nat) := do
  let z ← assess x
  let k ← x.q.a.said.what.received
  if 0<z.extinguished then some (k,z.extinguished) else none

theorem conditions_iff {q : Inquiry} {k} (r : q.a.said.what.received=some k) :
    Offset.qualifies {expiry:=q.rule} (paired q) q.t=true ↔ Conditions q k := by
  rw [Offset.qualifies_iff]
  simp only [Conditions,Offset.Eligible,recorded,r,Option.some.injEq,Offset.operative,if_pos rfl]
  simp

theorem used (q : Inquiry) :
    (answer q).extinguished =
      if Offset.qualifies {expiry:=q.rule} (paired q) q.t then extent q else 0 := rfl

theorem occurrence (x k n) : occurred x=some (k,n) ↔ Effect x k n := by
  simp only [occurred,bind,Option.bind_eq_some,assessed]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,t,b,w⟩
    split at w <;> try contradiction
    rename_i p
    cases w
    rw [used] at p
    split at p
    · rename_i c
      exact ⟨a,b,(conditions_iff b).mp c,by rw [used,if_pos c]; exact p,by rw [used,if_pos c]⟩
    omega
  · rintro ⟨a,b,c,p,e⟩
    have eq := (used x.q).trans (if_pos ((conditions_iff b).mpr c))
    refine ⟨_,⟨a,rfl⟩,k,b,?_⟩
    rw [eq,← e,if_pos p]

theorem absent (x) : occurred x=none ↔ ¬ ∃ k n, Effect x k n := by
  simp only [←occurrence]
  cases h : occurred x with
  | none => simp
  | some w => cases w; simp



def atReceipt (x : Input) (k : Moment) :=
  let a := x.q.a
  let b := {a.said with what:={a.said.what with received:=some k}}
  {x with q:={x.q with a:={a with said:=b}}}

def prospect (x : Input) (k : Moment) := occurred (atReceipt x k)

theorem actual_iff (x k n) : occurred x=some (k,n) ↔
    x.q.a.said.what.received=some k ∧ prospect x k=some (k,n) := by
  have eq (h : x.q.a.said.what.received=some k) : atReceipt x k=x := by
    simp only [atReceipt,← h]
  exact ⟨fun h => by
    have a := ((occurrence ..).mp h).2.1
    exact ⟨a,by rwa [prospect,eq a]⟩, fun ⟨a,h⟩ => by rwa [prospect,eq a] at h⟩

theorem posted {x k n} (h : Effect x k n) :
    assess x=some (answer x.q) ∧ (answer x.q).extinguished=n ∧
    (applied x.q).book=credit (prior x.q) x.q.a.via n ∧
    (applied x.q).book.due+n=(prior x.q).due ∧
    (applied x.q).counter+n=(counter x.q).price.b.units ∧
    (applied x.q).cash=sum (prior x.q).credits := by
  obtain ⟨a,b,c,p,e⟩ := h
  have yes := (conditions_iff b).mpr c
  have y : (applied x.q).used=n := (used x.q).trans ((if_pos yes).trans e.symm)
  have w : n ≤ (counter x.q).price.b.units :=
    e ▸ Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  refine ⟨(assessed ..).mpr ⟨a,rfl⟩,y,?_,by rw [←y]; exact (bounded _).2.2.1,?_,rfl⟩
  · change (if (applied x.q).used=0 then _ else credit _ _ (applied x.q).used)=_
    rw [y,if_neg (Nat.ne_of_gt p)]
    rfl
  · change (counter x.q).price.b.units-(applied x.q).used+n=_
    rw [y,Nat.sub_add_cancel w]

theorem balances {x k n} (h : Effect x k n) :
    let z := answer x.q
    z.debt.due=x.q.a.loan.file.face-(z.paidOnLoan+n) ∧
    z.works.openAmount=x.q.a.price.b.units-(z.paidOnWork+n) ∧
    z.paidOnLoan=received x.q.a.loan (shown x.q) ∧ z.paidOnWork=feePaid x.q.a x.q.t x.q.es := by
  have b := (posted h).2.2.2.1
  have m := (never_more x.q.a.loan (pre x.q)).2
  change (prior x.q).due=_ at m
  have u := (Passive.conserved x.q.a.loan (later x.q) (applied x.q).book).1
  have g := splitMoney x.q.a.loan (earlier x.q.a) (shown x.q)
  change received x.q.a.loan (pre x.q)+received x.q.a.loan (later x.q)=_ at g
  have eq : (applied x.q).used=n := (posted h).2.1
  dsimp only [answer,settle]
  refine ⟨?_,?_,rfl,rfl⟩ <;> omega



theorem release {x k n} (h : Effect x k n) :
    ((prior x.q).due=n ↔
      ∀ ps m,demand x.q.a.loan (applied x.q).book.due ps m=false) ∧
    ((prior x.q).due=n → ∀ ps m,demand x.q.a.loan (answer x.q).debt.due ps m=false) := by
  have b := (posted h).2.2.2.1
  have none (r : Nat) (e : r=0) (ps m) : demand x.q.a.loan r ps m=false := by
    rw [←Bool.not_eq_true,Passive.demand_iff,e]
    intro a
    have j := a.2.2.2.2
    omega
  refine ⟨⟨fun e => none _ (by omega),?_⟩,?_⟩
  · intro a
    have d := a [x.q.a.via] 1
    have w := h.1.1.2.2
    rw [←Bool.not_eq_true,every _ _ _ _ w.1 w.2.1] at d
    omega
  · intro e
    have u := (Passive.conserved x.q.a.loan (later x.q) (applied x.q).book).1
    apply none
    change (process _ _ _).due=0
    omega

theorem chronology {x k n} (h : Effect x k n) :
    Trace.Admissible (comparison x.q k n) ∧
    Trace.snapshot (comparison x.q k n) x.q.a.loan.file.deal k =
      pre x.q ++ [asPayment x.q k n] := by
  let q := x.q
  have r : q.a.said.what.received=some k := h.2.1
  have a : Ordered x := h.1.1.2.2.2.2.2.2.2.2
  have ord : Trace.Admissible (shown q) := Trace.ordered_subset a.2.1 _
  have sep (e) (m : e∈shown q) : e.uid≠q.a.said.uid ∧ e.time≠k := by
    have i := a.2.2 e (List.mem_filter.mp m).1
    exact ⟨i.1,fun eq => i.2.2.1 (eq.symm ▸ r)⟩
  have left (e) (m : e∈pre q) : e∈shown q ∧ e.time.earlier k=true := by
    simpa [pre,List.mem_filter,earlier,r] using m
  have right (e) (m : e∈later q) : e∈shown q ∧ k.earlier e.time=true := by
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    simp [earlier,r] at v
    exact ⟨u,((Moment.total _ _).resolve_left (by rw [v];decide)).resolve_left (sep e u).2⟩
  constructor
  · apply Timeline.join (Trace.ordered_subset ord _) (.cons _ _ (Trace.ordered_subset ord _) ?_)
    · intro e u j v
      have b := left e u
      rcases List.mem_cons.mp v with rfl | m
      · exact ⟨(sep e b.1).1,b.2⟩
      have c := right j m
      have lt := Moment.trans b.2 c.2
      refine ⟨fun eq => ?_,lt⟩
      rw [Trace.unique_id ord b.1 c.1 eq,Moment.before_iff] at lt
      omega
    · intro j v
      have c := right j v
      exact ⟨Ne.symm (sep j c.1).1,(Moment.before_iff ..).mp c.2⟩
  · let f := fun e : Step => e.deal==q.a.loan.file.deal && e.time.through k
    have l : ∀ e∈pre q,f e=true := by
      intro e m
      have y := left e m
      simp [f,((Trace.snapshot_iff ..).mp y.1).2.1,Moment.through,y.2]
    have t : (later q).filter f=[] := by
      apply List.filter_eq_nil.mpr
      intro e m
      have y := (right e m).2
      simp only [f,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at *
      omega
    have atK : f (asPayment q k n)=true := by simp [f,asPayment,Moment.through]
    change (pre q ++ asPayment q k n :: later q).filter f=pre q ++ [asPayment q k n]
    rw [keepBefore _ l,List.filter,atK]
    exact congrArg (List.append (pre q)) (congrArg (List.cons _) t)

theorem comparisonBooks {x k n} (h : Effect x k n) :
    report x.q.a.loan k (comparison x.q k n)=some (applied x.q).book ∧
    process x.q.a.loan (start x.q.a.loan) (comparison x.q k n)=(answer x.q).debt := by
  have a := h.1.1.2.2
  have e := (event_iff x.q.a.loan (asPayment x.q k n) x.q.a.via n).mpr
    ⟨rfl,rfl,a.2.1,⟨x.q.a.loan.file.group.holders.one,by simp [Parties.Side.ids],rfl⟩,h.2.2.2.1⟩
  obtain ⟨ord,cut⟩ := chronology h
  have w := (posted h).2.2.1
  constructor
  · rw [report,if_pos (by simp [ready_iff,a.1,Trace.ordered_iff,ord]),cut,
      split_run,process,applyOne,e,process,w]
    rfl
  · rw [comparison,split_run,process,applyOne,e]
    change process _ (credit (prior x.q) _ n) _=_
    rw [←w]
    rfl




def Simple (q : Inquiry) :=
  pre q=[] ∧ feePaid q.a q.t (q.es.filter (earlier q.a))=0 ∧
  q.loanLimit=none ∧ q.a.price.expiry=none ∧ q.a.price.permittedEarly=false ∧
  q.canPrepay=false ∧ q.loanLaw=false

theorem ledgerAgreement {x k} (a : Known x) (d : Simple x.q)
    (stamp : x.q.a.said.what.received=some k) (byCut : k.through x.q.t=true) :
    ledger .receipt x.q.a k []=some (applied x.q) := by
  obtain ⟨empty,paid,limit,expiry,early,can,law⟩ := d
  have entry := a.1.2.2
  have readyB := (ready_iff ..).mpr entry.1
  have who := (Parties.member_iff ..).mpr entry.2.1
  have eq : counter x.q=x.q.a := by simp [counter,net,paid]
  have old : paired x.q=Against.file .receipt x.q.a := by
    cases w : x.q.a.speaker <;>
      simp [paired,named,Assess.dated,Against.file,eq,limit,can,law,w,main]
    rw [← early]
  have mail := a.1.2.2.2.2.2.2.2.2.1 k stamp
  have ok : entitled .receipt x.q.a k =
      Offset.qualifies {expiry:=x.q.rule} (paired x.q) x.q.t := by
    simp only [entitled,readyB,who,Bool.true_and,old]
    cases w : x.q.a.speaker <;>
      simp [Offset.qualifies,Against.file,w,letter,Offset.operative,stamp,mail,
        Offset.available,Offset.barred,main,expiry,Option.any,byCut,show k.through k=true by simp [Moment.through]]
  refine (ledger_iff ..).mpr ⟨(mail_iff ..).mpr a.1.2.2.2.2.2.2.2.2.1,
    entry.2.2.1,by simp,entry.1,.nil,?_⟩
  have i : net x.q.a k []=x.q.a := by simp [net,feePaid]
  rw [i]
  simp only [applied,post,eq,ok,prior,empty]
  rfl



theorem moneyAndTime {x k n} (h : Effect x k n) :
    let q := x.q
    q.a.loan.file.object=.money q.work.currency ∧ q.a.price.b.object=.money q.work.currency ∧
    (Offset.Mature k (paired q).active.term ∨
      (match q.a.speaker with | .borrower => q.a.price.permittedEarly | .lender => q.loanLaw)=true) ∧
    (Offset.Mature k (paired q).passive.term ∨ q.canPrepay=true) ∧
    q.a.said.time.through k=true ∧ k.through q.t=true := by
  obtain ⟨_,_,eq,_,sent,cut,u,v,_⟩ := h.2.2.1
  have feeEq := (noReference (posted h).1).2.2.2.2.2.2.1
  have value : x.q.a.price.b.object=.money x.q.work.currency := by
    rw [feeEq]
    cases t : x.kind <;> simp [fee,t,sale,Sale.fee,Project.debt]
  have i := (independent x.q x.given.time).2
  refine ⟨?_,value,by rw [i.2] at u;exact Or.symm u,by rw [←i.1];exact Or.symm v,sent,cut⟩
  cases w : x.q.a.speaker <;>
    simp only [paired,named,Assess.dated,counter,net,w,main,File.route] at eq
  · exact eq.symm.trans value
  · exact eq.trans value

end Dogma.Plural.Against.SourceKind
