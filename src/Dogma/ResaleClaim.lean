import Dogma.ResaleClaimFacts




set_option autoImplicit false
namespace Dogma.Injury.Replace.ResaleClaim
open Redress (consequence newDuty)



inductive Check where | agreement | performance deriving DecidableEq, Repr

def harm (v : Side) (f : File) (y : Cover) (n : Nat) : Redress.Loss :=
  let b := owed v f.first
  ⟨f.damageKey,b.deal,b.key,b.creditor,b.debtor,y.next.unit.concluded,
    f.linked,f.first.unit.currency,n⟩

def title (v : Side) (f : File) (n : Nat) : Bond :=
  let b := owed v f.first
  ⟨f.damageKey,f.first.unit.deal,b.key,.derived b.key,b.debtor,b.creditor,
    .doAct,.money f.first.unit.currency,n⟩

def fresh (f : File) :=
  f.damageKey != f.first.unit.articleKey && f.damageKey != f.first.unit.priceKey

def Responsibility (f : File) : Prop :=
  f.damageKey≠f.first.unit.articleKey ∧ f.damageKey≠f.first.unit.priceKey ∧
  f.linked=true ∧ f.liable=true

def issue (v : Side) (f : File) (y : Cover) (n : Nat) :=
  if fresh f then consequence f.breach f.seen (harm v f y n) f.liable else none

theorem issue_iff (v f y n b) (ok : Facts v f y) :
    issue v f y n=some b ↔ Responsibility f ∧ 0<n ∧ b=title v f n := by
  have debt := ok.1.2.2.2.2.1
  have bad : f.breach.kind≠.none := by
    rcases ok.1.2.2.2.2.2.1 with k|k <;> rw [k] <;> decide
  obtain ⟨i,_,_,a,d,t⟩ := times _ _ _ ok
  have stamp : y.next.unit.concluded.inside f.breach.event f.seen=true := by
    simp only [Moment.inside,Bool.and_eq_true,Moment.through_iff] at i a d t ⊢
    omega
  have make : newDuty f.breach (harm v f y n)=title v f n := by
    simp only [newDuty,harm,title,debt]
    cases v <;> rfl
  have key : fresh f=true → f.damageKey≠(owed v f.first).key := by
    simp only [fresh,Bool.and_eq_true,bne_iff_ne]
    cases v
    · exact fun h => h.1
    · exact fun h => h.2
  rw [issue,Defects.if_result,Redress.cause,make]
  simp only [Redress.Interest,harm,debt,stamp,bad,ne_eq,not_false_eq_true,
    true_and,Responsibility]
  rw [←ne_eq]
  constructor
  · rintro ⟨u,⟨l,p⟩,c,_,rfl⟩
    obtain ⟨k,j⟩ := show f.damageKey≠f.first.unit.articleKey ∧ f.damageKey≠f.first.unit.priceKey
      from by simpa [fresh] using u
    exact ⟨⟨k,j,l,c⟩,p,rfl⟩
  · rintro ⟨⟨k,j,l,c⟩,p,rfl⟩
    have u : fresh f=true := by simp [fresh,k,j]
    exact ⟨u,⟨l,p⟩,c,key u,rfl⟩

def payments (f : File) (y : Cover) :=
  (records f).filter fun e => y.next.unit.concluded.through e.time

def accounts (k : Check) (v : Side) (f : File) (y : Cover) :=
  if k==.agreement || performed f y then
    (concretePrice v f y).filterMap fun z =>
      (issue v f y z.additional).map fun b => (b,balance b f.seen (payments f y))
  else []

def Conditions (k : Check) (v : Side) (f : File) (y : Cover) : Prop :=
  Facts v f y ∧ (k=.agreement ∨ Executed f y) ∧ Responsibility f

theorem accounts_iff (k v f y b a) :
    (b,a) ∈ accounts k v f y ↔
    Conditions k v f y ∧ 0<difference v f y ∧ b=title v f (difference v f y) ∧
    ∃ p, Received b f.seen (payments f y) p ∧ Balances (difference v f y) p a := by
  simp only [accounts,Price.on,Bool.or_eq_true,beq_iff_eq,performed_iff,
    Forfeit.mapped,Option.map_eq_some',Prod.mk.injEq,concretePrice_iff]
  constructor
  · rintro ⟨mode,z,⟨facts,rfl⟩,w,h,rfl,rfl⟩
    obtain ⟨resp,pos,eq⟩ := (issue_iff _ _ _ _ _ facts).mp h
    subst w
    exact ⟨⟨facts,mode,resp⟩,pos,rfl,(balance_iff ..).mp rfl⟩
  · rintro ⟨⟨facts,mode,resp⟩,pos,rfl,s⟩
    exact ⟨mode,_,⟨facts,rfl⟩,_,(issue_iff _ _ _ _ _ facts).mpr ⟨resp,pos,rfl⟩,
      rfl,(balance_iff ..).mpr s⟩


def requests (k : Check) (v : Side) (f : File) (y : Cover) :=
  (accounts k v f y).filterMap fun w =>
    if 0<w.2.openAmount then some {w.1.answer with quantity:=w.2.openAmount}
    else none

theorem requests_iff (k v f y r) :
    r ∈ requests k v f y ↔ Conditions k v f y ∧
    ∃ p, Received (title v f (difference v f y)) f.seen (payments f y) p ∧
      p<difference v f y ∧ r=(title v f (difference v f y-p)).answer := by
  simp only [requests,Forfeit.mapped,Defects.if_result,Option.some.injEq]
  constructor
  · rintro ⟨⟨b,a⟩,h,pos,rfl⟩
    obtain ⟨facts,_,rfl,p,rec,bal⟩ := (accounts_iff ..).mp h
    have eq : a.openAmount=difference v f y-p := by
      rw [←(settle_iff ..).mpr bal]
      rfl
    change 0<a.openAmount at pos
    refine ⟨facts,p,rec,by omega,?_⟩
    dsimp only
    rw [eq]
    rfl
  · rintro ⟨facts,p,rec,lt,rfl⟩
    have pos : 0<difference v f y := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    exact ⟨(_,settle (difference v f y) p),
      (accounts_iff ..).mpr ⟨facts,pos,rfl,p,rec,(settle_iff ..).mp rfl⟩,
      Nat.sub_pos_of_lt lt,rfl⟩




theorem seller_iff (k f y r) :
    r ∈ requests k .seller f y ↔
    Conditions k .seller f y ∧
    let n := y.next.count*(f.first.unit.price-y.next.unit.price)
    ∃ p, Received
      ⟨f.damageKey,f.first.unit.deal,f.first.unit.priceKey,.derived f.first.unit.priceKey,
       f.first.unit.buyer,f.first.unit.seller,.doAct,.money f.first.unit.currency,n⟩
      f.seen (payments f y) p ∧ p<n ∧
      r=⟨f.first.unit.seller,f.first.unit.buyer,.doAct,.money f.first.unit.currency,n-p⟩ := by
  rw [requests_iff]
  rfl


theorem throughRedress (k v f y r) (h : r ∈ requests k v f y) :
    let x := harm v f y (difference v f y)
    consequence f.breach f.seen x f.liable=some (title v f (difference v f y)) ∧
    Redress.demand f.breach f.seen x f.liable (records f)=some r.quantity ∧
    0<r.quantity := by
  obtain ⟨⟨facts,_,resp⟩,p,rec,lt,rfl⟩ := (requests_iff ..).mp h
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  have granted := (issue_iff v f y _ _ facts).mpr ⟨resp,pos,rfl⟩
  obtain ⟨_,c⟩ := (Defects.if_result ..).mp (show
    (if fresh f then consequence f.breach f.seen (harm v f y (difference v f y)) f.liable
     else none)=some _ from granted)
  exact ⟨c,(Redress.demand_iff ..).mpr ⟨_,c,facts.2.2.1.2.1,p,rec,rfl⟩,Nat.sub_pos_of_lt lt⟩

theorem sellerPath (k f y r) (h : r ∈ requests k .seller f y) :
    f.breach.debt=money f.first ∧
    (balance f.breach.debt f.stopped (records f)).openAmount=y.next.count*f.first.unit.price ∧
    f.stopped.earlier f.plannedEnd=true ∧ f.caused=.yes ∧
    y.next.unit.seller=f.first.unit.seller ∧ y.next.unit.buyer≠f.first.unit.buyer ∧
    y.next.unit.price<f.first.unit.price ∧
    r.byWhom=f.first.unit.seller ∧ r.against=f.first.unit.buyer ∧
    0<r.quantity ∧ r.quantity≤y.next.count*(f.first.unit.price-y.next.unit.price) := by
  obtain ⟨⟨facts,_⟩,p,_,lt,rfl⟩ := (seller_iff ..).mp h
  obtain ⟨d,s,b,_⟩ := resale _ _ facts
  obtain ⟨_,early,cause,_⟩ := times _ _ _ facts
  have cheaper : y.next.unit.price<f.first.unit.price := by
    by_cases w : y.next.unit.price<f.first.unit.price
    · exact w
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt w),Nat.mul_zero] at lt
    contradiction
  exact ⟨d,(unpaid _ _ facts).1,early,cause,s,b,cheaper,rfl,rfl,Nat.sub_pos_of_lt lt,
    Nat.sub_le ..⟩

theorem strict_iff (v f y r) : r ∈ requests .performance v f y ↔
    r ∈ requests .agreement v f y ∧ Executed f y := by
  simp only [requests_iff,Conditions]
  constructor
  · rintro ⟨⟨g,h,t⟩,w⟩
    exact ⟨⟨⟨g,.inl True.intro,t⟩,w⟩,h.resolve_left (by decide)⟩
  · rintro ⟨⟨⟨g,_,t⟩,w⟩,h⟩
    exact ⟨⟨g,.inr h,t⟩,w⟩

theorem route (f y e) :
    e ∈ payments f y ↔ ∃ x ∈ f.journal, x.entry=e ∧ x.part=.principal ∧
      y.next.unit.concluded.through e.time=true ∧ e.time.through f.seen=true := by
  simp only [payments,List.mem_filter,records,main_iff,entries]
  constructor
  · rintro ⟨⟨x,⟨m,s⟩,p,rfl⟩,a⟩
    exact ⟨x,m,rfl,p,a,s⟩
  · rintro ⟨x,m,rfl,p,a,s⟩
    exact ⟨⟨x,⟨m,s⟩,p,rfl⟩,a⟩



theorem distinct (k f y) (h : Conditions k .seller f y) (n e)
    (m : Qualifies (title .seller f n) e) :
    ¬Qualifies (money f.first) e ∧ ¬Qualifies (goods f.first) e ∧
    ¬Qualifies (money y.next) e ∧ ¬Qualifies (goods y.next) e := by
  obtain ⟨_,_,_,deals,_⟩ := resale _ _ h.1
  obtain ⟨a,b,_⟩ := h.2.2
  exact ⟨fun w => b (m.2.1.symm.trans w.2.1),fun w => a (m.2.1.symm.trans w.2.1),
    fun w => deals (w.1.symm.trans m.1),fun w => deals (w.1.symm.trans m.1)⟩


private theorem onePosting (xs : List Posting)
    (h : Trace.Admissible (xs.map Posting.entry)) (x y : Posting)
    (a : x ∈ xs) (b : y ∈ xs) (eid : x.entry.uid=y.entry.uid) : x=y := by
  induction xs with
  | nil => cases a
  | cons z zs ih =>
    cases h with
    | cons _ _ tail sep =>
      rcases List.mem_cons.mp a with rfl|ax
      · rcases List.mem_cons.mp b with rfl|ay
        · rfl
        · exact False.elim ((sep y.entry (List.mem_map.mpr ⟨y,ay,rfl⟩)).1 eid)
      · rcases List.mem_cons.mp b with rfl|ay
        · exact False.elim ((sep x.entry (List.mem_map.mpr ⟨x,ax,rfl⟩)).1 eid.symm)
        exact ih tail ax ay



theorem excluded (v f) (ok : Base v f) (x : Posting) (m : x ∈ entries f)
    (other : x.part≠.principal) (e) (h : e ∈ records f) : e.uid≠x.entry.uid := by
  obtain ⟨p,a,b,rfl⟩ := (main_iff ..).mp h
  intro eq
  have unique := onePosting (entries f) ok.1.2.2.2.2.2.2.1 p x a m eq
  exact other (unique ▸ b)



theorem marketIrrelevant (k f y qs) :
    requests k .seller {f with market:=qs} y=requests k .seller f y := by
  rfl



theorem fixedSide (f) : ¬ (Base .seller f ∧ Base .buyer f) := by
  rintro ⟨s,b⟩
  have same := s.2.2.2.2.1.symm.trans b.2.2.2.2.1
  have wrong : Object.money f.first.unit.currency=Object.thing f.first.unit.thing :=
    congrArg Bond.object same
  contradiction




theorem redress_iff (k v f y n) :
    (title v f n).answer ∈ requests k v f y ↔
    Facts v f y ∧ (k=.agreement ∨ Executed f y) ∧ fresh f=true ∧ 0<n ∧
    Redress.demand f.breach f.seen (harm v f y (difference v f y)) f.liable (records f)=some n := by
  constructor
  · intro h
    obtain ⟨⟨facts,checkMode,a,b,_⟩,_⟩ := (requests_iff ..).mp h
    obtain ⟨_,hit,pos⟩ := throughRedress _ _ _ _ _ h
    exact ⟨facts,checkMode,by simp [fresh,a,b],pos,hit⟩
  · rintro ⟨facts,mode,free,pos,hit⟩
    obtain ⟨b,c,_,p,rec,eq⟩ := (Redress.demand_iff ..).mp hit
    have ok : issue v f y (difference v f y)=some b := by rw [issue,if_pos free]; exact c
    obtain ⟨resp,_,rfl⟩ := (issue_iff _ _ _ _ _ facts).mp ok
    change difference v f y-p=n at eq
    exact (requests_iff ..).mpr ⟨⟨facts,mode,resp⟩,p,rec,by omega,by rw [eq]⟩

end Dogma.Injury.Replace.ResaleClaim
