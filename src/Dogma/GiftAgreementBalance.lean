import Dogma.GiftAgreement





set_option autoImplicit false
namespace Dogma.GiftAgreement
open Replacement InnerGift GiftSeries

structure Net where
  creditor : Int
  debtor : Int
  payer : Int
  deriving Repr, DecidableEq



def acquired (s : Benefit.Statement) : Option Nat :=
  if s.right == .noTransfer then some 0 else s.detail.map (·.acquired.units)

def net (b : Book) (q : Request) (z : Row) (v : Reading) : Option Net :=
  let paid : Int := q.f.paid
  let freed : Int := (b.principal.units : Int) - z.after.principal.units
  let offset : Int := (face b : Int) - face z.after + q.f.otherCompensation
  (acquired (z.read v)).map fun (n : Nat) =>
    ⟨paid-freed,freed-offset-n,offset+n-paid⟩



def Share (q : Request) (z : Row) (v : Reading) (n : Nat) :=
  ((z.read v).right = .noTransfer ∧ n=0) ∨
  (Entitled q.f v n ∧ Follows q.limits q.f.bond n ∧
    q.terms.due=q.f.t.due ∧ separate q.f.bond q.terms=true ∧
    ∃ t, Content q.f q.limits q.terms n t)

def Values (q : Request) (n : Nat) (s : Net) :=
  s.creditor=0 ∧ s.debtor + covered q.f + n = q.f.paid ∧
    s.payer + q.f.paid = (covered q.f : Int) + n

variable {q : Request} {b : Book} {z : Row} {m : Benefit.Meaning}
  {ps : List Paper} {o : Offer}

theorem acquired_iff (h : record b q m = some z) (v n) :
    acquired (z.read v) = some n ↔ Share q z v n := by
  have det := GiftSeries.detail_iff h v
  unfold acquired Share
  constructor
  · split
    · intro eq
      exact .inl ⟨(beq_iff_eq ..).mp (by assumption),(Option.some.inj eq).symm⟩
    intro eq
    obtain ⟨t,d,rfl⟩ := Option.map_eq_some'.mp eq
    obtain ⟨k,e,f,a,c,x⟩ := (det t).mp d
    have l : t.acquired.units = k := by rw [x.2.2.1]
    rw [l]
    exact .inr ⟨e,f,a,c,t,x⟩
  rintro (⟨e,rfl⟩|⟨e,f,a,c,t,x⟩)
  · simp [e]
  · have d := (det t).mpr ⟨n,e,f,a,c,x⟩
    have w := (GiftSeries.right_iff h v n).mpr e
    simp [w,d,x.2.2.1]

theorem ledger (h : record b q m = some z) (v) :
    net b q z v = (acquired (z.read v)).map fun (n : Nat) =>
      ⟨0,(q.f.paid : Int) - covered q.f - n,(covered q.f : Int) + n - q.f.paid⟩ := by
  obtain ⟨a,c,_⟩ := amounts h
  have k : covered q.f = debit q.f + q.f.otherCompensation := rfl
  unfold net
  cases acquired (z.read v) with
  | none => rfl
  | some n =>
    simp only [Option.map,Option.some.injEq,Net.mk.injEq]
    omega

theorem net_iff (h : record b q m = some z) (v s) :
    net b q z v = some s ↔ ∃ n, Share q z v n ∧ Values q n s := by
  rw [ledger h,Option.map_eq_some']
  apply exists_congr
  intro n
  rw [acquired_iff h]
  apply and_congr_right
  intro _
  cases s
  simp only [Net.mk.injEq,Values]
  omega

theorem conserved (h : record b q m = some z) {v s} (g : net b q z v = some s) :
    s.creditor=0 ∧ s.creditor+s.debtor+s.payer=0 ∧
    (0 < s.debtor ↔ s.payer < 0) := by
  obtain ⟨_,_,k,d,r⟩ := (net_iff h v s).mp g
  omega

theorem quote_iff (h : record b q m = some z) (s) :
    net b q z .quotation = some s ↔ LimitsMet q ∧
      s=⟨0,-(covered q.f : Int),covered q.f⟩ := by
  have c := projects h
  have e := ((cash_iff ..).mp c).2.2.2.1
  change z.quotation.right = _ at e
  rw [ledger h,Option.map_eq_some']
  have d := (cash_issued c).2
  change (∃ t, z.quotation.detail=some t) ↔ _ at d
  have full (t) (a : z.quotation.detail=some t) : t.acquired.units=q.f.paid := by
    have r := (((cash_iff ..).mp c).2.2.2.2 t).mp a
    rw [r.2.2.2.2.2.1]
  simp only [acquired,Row.read,e,show (View.entitled q.f.paid == .noTransfer)=false from rfl,
    Bool.false_eq_true,if_false,Option.map_eq_some']
  constructor
  · rintro ⟨n,⟨t,a,rfl⟩,rfl⟩
    refine ⟨d.mp ⟨t,a⟩,?_⟩
    rw [full t a,Net.mk.injEq]
    omega
  rintro ⟨l,rfl⟩
  obtain ⟨t,a⟩ := d.mpr l
  exact ⟨_,⟨t,a,rfl⟩,by rw [full t a,Net.mk.injEq]; omega⟩



theorem giftNet (h : posting b q o ps = some z) :
    (net b q z .explanation = some ⟨0,q.f.paid,-(q.f.paid : Int)⟩ ↔
      Agreed q o ps true) ∧
    (net b q z .explanation = none ↔ Agreed q o ps false) ∧
    (∀ s, net b q z .quotation = some s ↔ LimitsMet q ∧ s=⟨0,0,0⟩) := by
  obtain ⟨f,p,_,e⟩ := (posting_iff ..).mp h
  have r := (record_iff ..).mpr e
  have zero : covered q.f = 0 := by simp [covered,f.2.2.1,f.2.2.2.1]
  have eq (v) : net b q z v = (acquired (z.read v)).map fun (n : Nat) =>
      ⟨0,(q.f.paid : Int)-covered q.f-n,(covered q.f : Int)+n-q.f.paid⟩ := ledger r v
  have qt (s) : net b q z .quotation = some s ↔ LimitsMet q ∧
      s=⟨0,-(covered q.f : Int),covered q.f⟩ := quote_iff r s
  simp only [zero] at eq qt
  rw [eq]
  refine ⟨?_,?_,by simpa using qt⟩ <;>
    rcases (reading h).2.2 with ⟨_,a,v⟩|⟨_,a,v⟩ <;>
    have k := (fixed_iff ..).mpr v <;>
    simp [Row.read,a,acquired,← fixed_iff,k,Evidence.ofOption]

theorem ownNet (h : record b q m = some z) (all : debit q.f=q.f.paid) :
    net b q z .explanation = some ⟨0,0,0⟩ ∧
    (∀ s, net b q z .quotation = some s ↔ LimitsMet q ∧
      s=⟨0,-(q.f.paid : Int),q.f.paid⟩) ∧
    ((z.after.principal.units=0 ∧ face z.after=0) ↔
      b.principal.units=q.f.paid ∧ face b=q.f.paid) := by
  obtain ⟨_,other,_,_,a⟩ := own_payment h all
  obtain ⟨n,l,_⟩ := amounts h
  have c : covered q.f = q.f.paid := by
    change debit q.f + q.f.otherCompensation = _
    rw [all,other,Nat.add_zero]
  refine ⟨?_,fun s => by rw [quote_iff h,c],by omega⟩
  rw [ledger h,c]
  simp [Row.read,a,acquired]



structure OtherClaims where
  claims : List Bond := []
  complete : Bool := false
  deriving Repr, DecidableEq

def Other (q : Request) (i : OtherClaims) :=
  ∃ d ∈ i.claims, d.debtor=q.f.person ∧ d.creditor=q.f.bond.creditor ∧ 0<d.units

def side (q : Request) (i : OtherClaims) : Evidence :=
  if i.claims.any (fun d =>
      d.debtor == q.f.person && d.creditor == q.f.bond.creditor && decide (0<d.units))
  then .yes else if i.complete then .no else .unknown

theorem side_iff (q i) :
    (side q i = .yes ↔ Other q i) ∧
    (side q i = .no ↔ i.complete=true ∧ ¬Other q i) ∧
    (side q i = .unknown ↔ i.complete=false ∧ ¬Other q i) := by
  have a : (i.claims.any fun d =>
      d.debtor == q.f.person && d.creditor == q.f.bond.creditor && decide (0<d.units)) =
      true ↔ Other q i := by simp [Other,List.any_eq_true,and_assoc]
  simp only [side,← a]
  cases i.claims.any (fun d =>
      d.debtor == q.f.person && d.creditor == q.f.bond.creditor && decide (0<d.units)) <;>
    cases i.complete <;> decide




def closed (q : Request) (z : Row) (i : OtherClaims) : Bool :=
  debit q.f == q.f.paid && z.after.principal.units == 0 && face z.after == 0 &&
  side q i == .no && z.explanation.right == .noTransfer

theorem closed_iff (h : record b q m = some z) (i) :
    closed q z i = true ↔
    (∃ d, q.f.own=some d ∧ Debit b q.f d ∧
      d.against.debtor=q.f.person ∧ d.against.creditor=q.f.bond.debtor ∧
      d.amount=q.f.paid ∧ d.against.units=q.f.paid) ∧
    b.principal.units=q.f.paid ∧ i.complete=true ∧ ¬ Other q i := by
  simp only [closed,Bool.and_eq_true,beq_iff_eq,(side_iff ..).2.1]
  constructor
  · rintro ⟨⟨⟨⟨a,n⟩,j⟩,k⟩,_⟩
    obtain ⟨⟨d,g,v,x,w,t,f⟩,_⟩ := own_payment h a
    have m := (amounts h).1
    exact ⟨⟨d,g,v,w,t,x,by omega⟩,by omega,k⟩
  rintro ⟨⟨d,g,_,_,_,x,t⟩,s,i⟩
  have a : debit q.f=q.f.paid := by simp [debit,g,x]
  obtain ⟨⟨e,k,_,_,_,_,f⟩,_,_,_,no⟩ := own_payment h a
  obtain rfl := Option.some.inj (g.symm.trans k)
  have m := (amounts h).1
  exact ⟨⟨⟨⟨a,by omega⟩,by omega⟩,i⟩,by rw [no]⟩

inductive Review where
  | absent
  | incompatible
  | response (answer : Evidence)
  deriving Repr, DecidableEq

structure File where
  book : Book
  request : Request
  offer : Option Offer := none
  papers : List Paper := []
  other : OtherClaims := {}
  deriving Repr, DecidableEq

def review (f : File) : Review :=
  match f.offer with
  | none => .absent
  | some o => if fits f.request o then .response (evidence f.request o f.papers)
              else .incompatible



def decideRow (f : File) : Option Row :=
  match f.offer with
  | none => if f.request.f.gift == none then record f.book f.request f.request.benefit else none
  | some o => posting f.book f.request o f.papers

def Decision (f : File) (z : Row) :=
  match f.offer with
  | none => f.request.f.gift = none ∧ Entry f.book f.request f.request.benefit z
  | some o => Finding f.book f.request o f.papers z

theorem decision_iff (f z) : decideRow f = some z ↔ Decision f z := by
  unfold decideRow Decision
  cases f.offer with
  | none =>
    cases k : f.request.f.gift <;> simp [k,record_iff]
  | some o => exact finding_iff ..

structure Report where
  bank : Option GiftSeries.Receipt
  assent : Review
  other : Evidence
  row : Option Row
  author : Option Net
  quotation : Option Net
  triangle : Option Bool
  deriving Repr, DecidableEq

def evaluate (f : File) : Report :=
  let q := f.request
  let z := decideRow f
  ⟨cash (outside f.book) q,review f,side q f.other,z,
    z.bind fun x => net f.book q x .explanation,
    z.bind fun x => net f.book q x .quotation,
    z.map fun x => closed q x f.other⟩

theorem bank_iff (f r) : (evaluate f).bank = some r ↔
    Settled (outside f.book) f.request r := cash_iff ..

theorem oneAct (f : File) (h : (evaluate f).row = some z) :
    (evaluate f).bank = some z.cash ∧
    z.after.history = f.book.history ++ [f.request.f.act] ∧
    z.after.principal.units + f.request.f.paid = f.book.principal.units ∧
    z.after.principal.answer.against ≠ f.request.f.person := by
  change decideRow f = some z at h
  change cash (outside f.book) f.request = some z.cash ∧ _
  have ext : cash (outside f.book) f.request = some z.cash ∧
      z.after.history = f.book.history ++ [f.request.f.act] ∧
      z.after.principal.units + f.request.f.paid = f.book.principal.units := by
    unfold decideRow at h
    cases w : f.offer with
    | none =>
      simp only [w] at h
      split at h
      · exact ⟨projects h,(amounts h).2.2.1,(amounts h).1⟩
      contradiction
    | some o =>
      simp only [w] at h
      exact ⟨(payment h).1,(payment h).2.2⟩
  exact ⟨ext.1,ext.2.1,ext.2.2,(actual_payment ext.1 0).2.2.2.2.2⟩

theorem ordinary (f : File) (w : f.offer=none) (h : (evaluate f).row=some z) :
    z.gift=.other ∧ record f.book f.request f.request.benefit=some z := by
  have v := (decision_iff ..).mp h
  rw [Decision,w] at v
  have r := (record_iff ..).mpr v.2
  refine ⟨?_,r⟩
  cases s : z.gift with
  | other => rfl
  | given =>
    obtain ⟨_,_,k,_⟩ := (given_iff r).mp s
    exact False.elim (Option.noConfusion (v.1.symm.trans k.2.2.2.2))
  | intended =>
    obtain ⟨_,_,k⟩ := (intended_iff r).mp s
    exact False.elim (Option.noConfusion (v.1.symm.trans k.1.2.2.2.2))

theorem triangle_iff (f : File) :
    (evaluate f).triangle = some true ↔
    f.offer=none ∧ f.request.f.gift=none ∧
    Admitted f.book f.request f.request.benefit ∧
    (∃ d, f.request.f.own=some d ∧ Debit f.book f.request.f d ∧
      d.against.debtor=f.request.f.person ∧ d.against.creditor=f.request.f.bond.debtor ∧
      d.amount=f.request.f.paid ∧ d.against.units=f.request.f.paid) ∧
    f.book.principal.units=f.request.f.paid ∧
    f.other.complete=true ∧ ¬Other f.request f.other := by
  change (decideRow f).map _ = some true ↔ _
  rw [Option.map_eq_some']
  constructor
  · rintro ⟨z,h,k⟩
    have d := (decision_iff ..).mp h
    cases w : f.offer with
    | none =>
      rw [Decision,w] at d
      exact ⟨rfl,d.1,d.2.1,(closed_iff ((record_iff ..).mpr d.2) _).mp k⟩
    | some o =>
      rw [Decision,w] at d
      obtain ⟨_,_,_,_,j⟩ := d.2
      have p := (paid_bounds _ j.1.payment.paid).1
      change 0 < f.request.f.paid at p
      simp [closed,debit,d.1.2.2.1,Nat.ne_of_lt p] at k
  rintro ⟨w,g,a,t⟩
  have h : ∃ z, record f.book f.request f.request.benefit=some z := by
    rw [record,if_pos ((qualifies_iff ..).mpr a)]
    exact ⟨_,rfl⟩
  obtain ⟨z,j⟩ := h
  exact ⟨z,(decision_iff ..).mpr (by rw [Decision,w]; exact ⟨g,(record_iff ..).mp j⟩),
    (closed_iff j _).mpr t⟩



theorem outcome_iff (f : File) (w : f.offer=some o) (a : Bool) :
    (∃ x, (evaluate f).row=some x ∧ x.gift=label a ∧
      (evaluate f).assent=.response (Evidence.ofOption (some a)) ∧
      (evaluate f).bank=some x.cash ∧
      x.quotation.right=.entitled f.request.f.paid ∧
      x.explanation=⟨if a then .noTransfer else .unreconciled,none⟩ ∧
      (evaluate f).author=(if a then
        some ⟨0,f.request.f.paid,-(f.request.f.paid : Int)⟩ else none) ∧
      (∀ s, (evaluate f).quotation=some s ↔ LimitsMet f.request ∧ s=⟨0,0,0⟩)) ↔
    Base f.book f.request ∧ Fits f.request o ∧
      Reports f.request o f.papers a ∧ ¬Reports f.request o f.papers (!a) := by
  have eq : decideRow f = posting f.book f.request o f.papers := by rw [decideRow,w]
  constructor
  · rintro ⟨x,r,l,_⟩
    exact (stage_iff ..).mp ⟨x,eq.symm.trans r,l⟩
  rintro ⟨b,k,v⟩
  obtain ⟨x,r,g⟩ := (stage_iff ..).mpr ⟨b,k,v⟩
  have facts := (reading r).2.2
  have labelEq : x.explanation=⟨if a then .noTransfer else .unreconciled,none⟩ := by
    cases a <;> rcases facts with ⟨h,t,_⟩|⟨h,t,_⟩ <;> simp_all only [label,if_true,
      Bool.false_eq_true,if_false,Stage.noConfusion]
  refine ⟨x,eq.trans r, g,?_,(payment r).1,(reading r).1,labelEq,?_,?_⟩
  · change review f = _
    rw [review,w]
    simp only [(fits_iff ..).mpr k,if_true,(fixed_iff ..).mpr v]
  · simp only [evaluate,eq,r,Option.bind]
    cases a
    · exact (giftNet r).2.1.mpr v
    · exact (giftNet r).1.mpr v
  · simp only [evaluate,eq,r,Option.bind]
    exact (giftNet r).2.2



theorem transfer_iff (f : File) {x : GiftSeries.Receipt}
    (bank : (evaluate f).bank=some x) (p : Portion) :
    x.quotation.detail=some p ↔
      let q := f.request
      LimitsMet q ∧ Content q.f q.limits q.terms q.f.paid p ∧
        ∃ s : Cession.Share, Cession.Change (Cession.Third.title q.f q.limits q.terms)
          (Cession.Third.file q.f q.receipt.uid) q.cut true s ∧
          s.source=q.receipt.uid ∧ s.atDate=q.receipt.time ∧ Cession.Third.project s=p := by
  have h := (bank_iff ..).mp bank
  have eq : x.quotation = quote f.request := ((GiftSeries.quote_iff h.1 _).mpr h.2.2.2).symm
  constructor
  · intro t
    have c := ((h.2.2.2.2 p).mp t).2.2.2
    rw [eq] at t
    obtain ⟨l,s⟩ := (quote_origin h.1 p).mp t
    exact ⟨l,c,s⟩
  rintro ⟨l,_,s⟩
  rw [eq]
  exact (quote_origin h.1 p).mpr ⟨l,s⟩

theorem interests (f : File) (h : (evaluate f).triangle=some true) :
    (evaluate f).other=.no ∧ (evaluate f).author=some ⟨0,0,0⟩ ∧
    (∀ s, (evaluate f).quotation=some s ↔ LimitsMet f.request ∧
      s=⟨0,-(f.request.f.paid : Int),f.request.f.paid⟩) := by
  have plain := ((triangle_iff ..).mp h).1
  change (decideRow f).map _ = some true at h
  obtain ⟨x,r,c⟩ := Option.map_eq_some'.mp h
  have row := (ordinary f plain r).2
  simp only [closed,Bool.and_eq_true,beq_iff_eq] at c
  have n := ownNet row c.1.1.1.1
  simp only [evaluate,r,Option.bind]
  exact ⟨c.1.2,n.1,n.2.1⟩




theorem unresolved_iff (f : File) (w : f.offer=some o)
    (b : Base f.book f.request) (k : Fits f.request o) :
    (∃ x, (evaluate f).bank=some x ∧ Settled (outside f.book) f.request x) ∧
    ((evaluate f).row=none ↔
      (evaluate f).assent=.response .unknown ∨
      (evaluate f).assent=.response .conflict) := by
  constructor
  · have e : ∃ x, cash (outside f.book) f.request = some x := by
      rw [cash,if_pos ((GiftSeries.received_iff ..).mpr b.1)]
      exact ⟨_,rfl⟩
    obtain ⟨x,h⟩ := e
    exact ⟨x,h,(cash_iff ..).mp h⟩
  simp only [evaluate,decideRow,review,w,(fits_iff ..).mpr k,if_true,Review.response.injEq]
  refine ⟨?_,fun h => blocked h _⟩
  intro noneSeen
  have impossible (a : Bool)
      (r : evidence f.request o f.papers = Evidence.ofOption (some a)) : False := by
    obtain ⟨x,h,_⟩ := (stage_iff ..).mpr ⟨b,k,(fixed_iff ..).mp r⟩
    rw [noneSeen] at h
    contradiction
  cases e : evidence f.request o f.papers with
  | yes => exact False.elim (impossible true e)
  | no => exact False.elim (impossible false e)
  | unknown => exact .inl rfl
  | conflict => exact .inr rfl

end Dogma.GiftAgreement
