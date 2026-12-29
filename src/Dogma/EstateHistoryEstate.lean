import Dogma.EstateHistoryPayment





set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.History
open Promise Promise.Portfolio

def filed (h : Input) (f : File) :=
  f.event == h.notice.event &&
  Residual.listed h.cover (before h) h.cut f h.direct &&
  f.rows.all (fun r => r.grant.known.through h.start)

def Inventory (h : Input) (f : File) :=
  f.event = h.notice.event ∧ f.complete = .yes ∧ f.rows ≠ [] ∧
  EventKeys.Unique (f.rows.map (fun r => r.grant.heir)) ∧ EventKeys.Unique (keys f.rows) ∧
  total (f.rows.map (fun r => r.grant.value)) = f.verifiedTotal ∧
  f.shape.debtor.personal = false ∧ f.shape.debtor.otherwise = false ∧
  0 < (before h).due ∧
  ∀ r ∈ f.rows, r.grant.known.through h.start = true ∧
    Mortal.Accepted f.event r.grant h.cut h.cut ∧
    r.grant.heir ≠ h.cover.guaranty.surety ∧ r.grant.heir ≠ h.main.source.debt.creditor ∧
    total (r.assets.map Asset.value) = r.grant.value

theorem filed_iff (h f) (c : Current h) : filed h f = true ↔ Inventory h f := by
  simp only [filed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,and_assoc]
  constructor
  · rintro ⟨id,ok,times⟩
    obtain ⟨dh,da,all⟩ := Residual.each _ _ _ _ _ ok
    obtain ⟨_,_,_,_,_,pos⟩ := Residual.paid _ _ _ _ _ ok
    simp only [Residual.listed,Residual.table,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.all_eq_true,and_assoc] at ok
    obtain ⟨yes,ne,_,_,sum,_,_,_,_,_,out,_,rows⟩ := ok
    obtain ⟨_,_,_,_,p,q,_⟩ := (Mortal.transmitted ..).mp out
    refine ⟨id,yes,ne,dh,da,sum,p,q,pos,?_⟩
    intro r m
    obtain ⟨_,acq,_,apart,other⟩ := all r m
    obtain ⟨_,_,accepted,_⟩ := (Mortal.entitled ..).mp acq
    have k := rows r m
    simp only [Residual.row,Bool.and_eq_true,beq_iff_eq] at k
    exact ⟨times r m,accepted,apart,other,k.1.2⟩
  rintro ⟨id,yes,ne,dh,da,sum,p,q,pos,rows⟩
  obtain ⟨l,_,_,_,hist,past⟩ := c
  obtain ⟨_,learn,byCut,who,keysApart,signed,born,_⟩ := l
  obtain ⟨_,_,distinct,_,sorted,each⟩ := hist
  have passed : f.event.happened.through h.cut = true := by
    rw [id]
    rw [Moment.through_iff] at learn byCut ⊢
    omega
  rw [←id] at who signed born past
  let file := Residual.record (before h) h.cut f h.direct
  have out : Mortal.outcome file h.cut true = some (.estate,(before h).due) := by
    refine (Mortal.transmitted ..).mpr
      ⟨⟨distinct,sorted,?_⟩,who,passed,rfl,p,q,fromDebtor h,(received_iff ..).mp rfl,rfl⟩
    intro e m
    exact ⟨(each _ m).1,(each _ m).2.2,fun _ => past _ m⟩
  refine ⟨id,?_,fun r m => (rows r m).1⟩
  simp only [Residual.listed,Residual.table,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    bne_iff_ne,List.all_eq_true,EventKeys.distinct_iff,and_assoc]
  refine ⟨yes,ne,dh,da,sum,born,signed,rfl,rfl,fun e m => (each e m).2.1,out,keysApart,?_⟩
  intro r m
  obtain ⟨_,acc,apart,other,assets⟩ := rows r m
  simp only [Residual.row,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨⟨apart,assets⟩,(Mortal.recovery ..).mpr
    ⟨(Mortal.entitled ..).mpr ⟨_,out,acc,pos,rfl⟩,other,Or.inl ⟨rfl,rfl⟩⟩⟩

def payment (h : Input) (f : File) (t : Moment) (k : Key) (e : Item Delivery) :=
  if filed h f then move h f.shape t k e else none

theorem onFile (h f t k e w z) : payment h f t k e = some (w,z) ↔
    Inventory h f ∧ move h f.shape t k e = some (w,z) := by
  constructor
  · unfold payment
    split
    · rename_i a
      intro ok
      exact ⟨(filed_iff _ _ ((recorded ..).mp ok).1).mp a,ok⟩
    intro no; cases no
  rintro ⟨a,ok⟩
  rw [payment,if_pos ((filed_iff _ _ ((recorded ..).mp ok).1).mpr a)]
  exact ok

theorem payment_iff (h f t k e w z) : payment h f t k e = some (w,z) ↔
    Inventory h f ∧ Clear h f.shape t k e ∧
    ∃ r, (Current h ∧ Within h.cover (net h) h.cut ∧ 0 < r.qty ∧
     r = Writ h r.qty ∧ Fits h r.qty ∧ ¬ Fits h (r.qty+1)) ∧
     Proper h.cover (net h) h.main.terms h.cut t e r ∧ figures (net h) h.main.terms e r = (w,z) := by
  simp only [onFile,move_iff,demand_iff]

def checkedPayment (h : Input) (x : DebtBalance) (f : File) (t : Moment)
    (k : Key) (e : Item Delivery) :=
  if agrees h x then payment h f t k e else none

theorem checked_iff (h x f t k e w z) : checkedPayment h x f t k e = some (w,z) ↔
    payment h f t k e = some (w,z) ∧ x.file = h.main.source ∧ x.principal = h.main.source.debt ∧
    x.currency = h.currency ∧ x.component = .principal ∧
    fromDebtor h + (prior h).here + x.due = h.main.source.debt.units := by
  have aux : checkedPayment h x f t k e = some (w,z) ↔
      payment h f t k e = some (w,z) ∧ agrees h x = true := by
    cases a : agrees h x <;> simp [checkedPayment,a]
  rw [aux]
  refine and_congr_right fun ok => agrees_iff _ _ ?_
  exact ((recorded ..).mp ((onFile ..).mp ok).2).1.2.1

theorem incomplete (h f t k e) (no : f.complete ≠ .yes) :
    payment h f t k e = none := by
  simp [payment,filed,Residual.listed,Residual.table,no]



theorem compatible (h f t k e) (c : Current h) (v : Inventory h f)
    (l : Clear h f.shape t k e) (zero : (prior h).here = 0) :
    ask h = Residual.openCase h.cover (before h) h.cut f h.direct ∧
    payment h f t k e = Residual.payment h.cover (before h) h.main.terms h.cut t e f h.direct := by
  have file := (filed_iff _ _ c).mpr v
  have list := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp file).1).2
  have old : net h = before h := by simp [net,before,balanceAt,zero]
  have good := (qualified_iff ..).mpr c
  have fresh := (clear_iff ..).mpr l
  obtain ⟨_,_,allowed,_,same,disj,_⟩ := l
  have dis : EventKeys.disjoint (Residual.prior h.cut h.direct) [e] = true := by
    simpa [EventKeys.disjoint_iff] using disj
  change Residual.prior t h.direct = Residual.prior h.cut h.direct at same
  simp [ask,good,old,Residual.openCase,list,payment,file,move,fresh,
    Residual.payment,same,dis,allowed]

def acquired (h : Input) (z : Transfer.Result) := (prior h).here + z.successor.units

theorem parties (h f t k e w z r) (ok : payment h f t k e = some (w,z)) (m : r ∈ f.rows) :
    let a := Residual.record (before h) h.cut f h.direct
    Mortal.acquire a r.grant h.cut h.cut true = some (Residual.came (before h) r) ∧
    Mortal.enforce a r.grant h.cut h.cut true false false =
      some (Residual.came (before h) r,.separate,min (before h).due (usable r)) ∧
    against z r = {Residual.came (before h) r with
      creditor := h.cover.guaranty.surety, units := z.successor.units} ∧
    (against z r).creditor ≠ (against z r).debtor ∧
    Mortal.limit a r.grant (against z r) = min z.successor.units (usable r) ∧
    z.held + acquired h z = (before h).due := by
  obtain ⟨v,b⟩ := (onFile ..).mp ok
  have file := (filed_iff _ _ ((recorded ..).mp b).1).mpr v
  have list := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp file).1).2
  obtain ⟨_,ac,limit,other,_⟩ := (Residual.each _ _ _ _ _ list).2.2 _ m
  obtain ⟨_,_,_,_,id,_⟩ := identifies _ _ _ _ _ _ _ b
  have total := (conserved _ _ _ _ _ _ _ b).2.1
  have id' : against z r = {Residual.came (before h) r with
      creditor := h.cover.guaranty.surety, units := z.successor.units} := by
    unfold against
    conv => lhs; rw [id]
    rfl
  refine ⟨ac,limit,id',by rw [id']; exact Ne.symm other,rfl,?_⟩
  change z.held + ((prior h).here + z.successor.units) =
    h.main.source.debt.units - fromDebtor h
  omega

theorem pool (h f) (ok : Inventory h f) :
    estate f + total (f.rows.map (fun r => r.grant.consumed)) = f.verifiedTotal := by
  obtain ⟨id,yes,ne,dh,da,sum,per,oth,pos,rows⟩ := ok
  have each (r) (m : r ∈ f.rows) : r.grant.consumed ≤ r.grant.value :=
    (rows r m).2.1.2.2.2.2.2.2.2.2.2
  rw [←sum]
  unfold estate limits
  clear rows sum id yes ne dh da per oth pos
  generalize f.rows = rs at *
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have head := each r (List.mem_cons_self ..)
    have rest := ih (fun b m => each b (List.mem_cons_of_mem _ m))
    simp only [List.map,total,usable]
    omega



def split (h : Input) (z : Transfer.Result) (f : File) (xs : List Share) :=
  division {z with successor := {z.successor with units := acquired h z}} f xs

def Possible (h : Input) (z : Transfer.Result) (f : File) (a b : Nat) :=
  ∃ xs, split h z f xs = true ∧ leftSum xs = a ∧ rightSum xs = b

theorem possible_iff (h z f a b) : Possible h z f a b ↔
    a ≤ z.held ∧ b ≤ acquired h z ∧ a+b ≤ estate f :=
  Heirs.feasible {z with successor := {z.successor with units := acquired h z}} f a b

theorem allPaid_iff (h f t k e w z) (ok : payment h f t k e = some (w,z)) :
    Possible h z f z.held (acquired h z) ↔
    h.main.source.debt.units ≤ fromDebtor h + estate f := by
  have total := (conserved _ _ _ _ _ _ _ ((onFile ..).mp ok).2).2.1
  rw [possible_iff,acquired]
  omega



def LossAt (h : Input) (z : Transfer.Result) (f : File) (a loss : Nat) :=
  ∃ b, Possible h z f a b ∧ b + loss = acquired h z

theorem loss_iff (h z f a loss) : LossAt h z f a loss ↔
    a ≤ z.held ∧ a ≤ estate f ∧
    acquired h z - (estate f - a) ≤ loss ∧ loss ≤ acquired h z := by
  simp only [LossAt,possible_iff]
  constructor
  · rintro ⟨b,_,_⟩; omega
  intro facts
  exact ⟨acquired h z - loss,by omega⟩

theorem fullLoss_iff (h f t k e w z loss) (ok : payment h f t k e = some (w,z))
    (full : z.held = 0) : LossAt h z f 0 loss ↔
    h.main.source.debt.units - fromDebtor h - estate f ≤ loss ∧
    loss ≤ h.main.source.debt.units - fromDebtor h := by
  have total := (conserved _ _ _ _ _ _ _ ((onFile ..).mp ok).2).2.1
  rw [loss_iff,acquired]
  omega

theorem attainable (h z f) :
    LossAt h z f 0 (acquired h z - estate f) ∧
    (∀ loss, LossAt h z f 0 loss → acquired h z - estate f ≤ loss) ∧
    (∀ b,
      (b + (acquired h z - estate f) = acquired h z ↔ b = min (acquired h z) (estate f))) := by
  simp only [loss_iff]
  refine ⟨by omega,fun l p => by omega,fun b => by omega⟩


theorem forgotten (h z f) :
    acquired h z - estate f =
      z.successor.units - estate f + min (prior h).here (acquired h z - estate f) := by
  unfold acquired
  omega



theorem samePlans_iff (h g z f) :
    (∀ a b, Possible h z f a b ↔ Possible g z f a b) ↔
    min (acquired h z) (estate f) = min (acquired g z) (estate f) := by
  simp only [possible_iff]
  constructor
  · intro all
    have u := all 0 (min (acquired h z) (estate f))
    have v := all 0 (min (acquired g z) (estate f))
    omega
  intro eq a b
  omega



structure Account where
  direct : Nat
  previous : Amounts
  paid : Item Delivery
  balance : Routes.Tape.Balance
  transfer : Transfer.Result
  rightOfSurety : Nat
  available : Nat
  leastLoss : Nat
  deriving Repr, DecidableEq

def accountOf (h : Input) (f : File) (e : Item Delivery)
    (w : Routes.Tape.Balance) (z : Transfer.Result) : Account :=
  ⟨fromDebtor h,prior h,e,w,z,acquired h z,estate f,acquired h z - estate f⟩

def account (h : Input) (f : File) (t : Moment) (k : Key) (e : Item Delivery) :=
  (payment h f t k e).map fun y => accountOf h f e y.1 y.2

theorem account_iff (h f t k e y) : account h f t k e = some y ↔
    payment h f t k e = some (y.balance,y.transfer) ∧
    y.direct = fromDebtor h ∧ y.previous = prior h ∧ y.paid = e ∧
    y.rightOfSurety = y.previous.here + y.transfer.successor.units ∧
    y.available = estate f ∧ y.leastLoss = y.rightOfSurety - y.available := by
  rw [account,Option.map_eq_some']
  constructor
  · rintro ⟨⟨w,z⟩,ok,rfl⟩
    exact ⟨ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rintro ⟨ok,a,b,d,g,s,l⟩
  refine ⟨_,ok,?_⟩
  cases y
  simp only at *
  subst_vars
  rfl

theorem accountBounds (h f t k e y) (ok : account h f t k e = some y) :
    y.direct + y.transfer.held + y.rightOfSurety = h.main.source.debt.units ∧
    y.transfer.successor.units + y.balance.excessP = y.paid.what.units ∧
    (∀ l, h.cover.guaranty.totalPaymentLimit = some l → y.rightOfSurety + y.previous.other ≤ l) ∧
    (∀ loss, LossAt h y.transfer f 0 loss ↔ y.leastLoss ≤ loss ∧ loss ≤ y.rightOfSurety) := by
  obtain ⟨p,a,b,d,g,s,l⟩ := (account_iff ..).mp ok
  obtain ⟨_,all,spent,cap,ex,_⟩ := conserved _ _ _ _ _ _ _ ((onFile ..).mp p).2
  rw [a,d,l,s,g,b]
  refine ⟨by omega,ex,?_,?_⟩
  · intro n u
    have limit := cap n u
    omega
  intro loss
  simp [loss_iff,acquired]



structure Answer where
  barred : Bool
  request : Option Suit
  title : Option (Routes.Tape.Balance × Transfer.Result)
  detail : Option Account
  deriving Repr, DecidableEq

def assess (h : Input) (p : Mortal.Profile) (f : Option File)
    (t : Moment) (k : Key) (e : Item Delivery) : Answer :=
  ⟨barred h (target h),ask h,move h p t k e,
   f.bind fun g => if g.shape = p then account h g t k e else none⟩

theorem withoutInventory (h p t k e) :
    assess h p none t k e = ⟨barred h (target h),ask h,move h p t k e,none⟩ ∧
    ((assess h p none t k e).barred = true ↔ Linked h) := by
  exact ⟨rfl,by change barred h (target h) = true ↔ _; simp [barred_iff]⟩

theorem unchanged (h p f g t k e) :
    let x := assess h p f t k e
    let y := assess h p g t k e
    x.barred = y.barred ∧ x.request = y.request ∧ x.title = y.title := ⟨rfl,rfl,rfl⟩

theorem detail_iff (h p f t k e y) :
    (assess h p f t k e).detail = some y ↔
    ∃ g, f = some g ∧ g.shape = p ∧ account h g t k e = some y := by
  cases f with
  | none => simp [assess]
  | some g => by_cases a : g.shape = p <;> simp [assess,a]

theorem coherent (h p f t k e y) (ok : (assess h p f t k e).detail = some y) :
    let a := assess h p f t k e
    a.barred = true ∧ a.title = some (y.balance,y.transfer) ∧
    ∃ r, a.request = some r ∧ r.principal = k ∧ r.p = y.transfer.successor.creditor ∧
      y.transfer.successor.units = min r.qty e.what.units := by
  obtain ⟨g,rfl,rfl,result⟩ := (detail_iff ..).mp ok
  have step := ((onFile ..).mp ((account_iff ..).mp result).1).2
  obtain ⟨_,r,q,_,eq⟩ := (move_iff ..).mp step
  obtain ⟨c,_,_,id⟩ := (ask_iff ..).mp q
  obtain ⟨_,_,_,_,_,key,_,_,_⟩ := identifies _ _ _ _ _ _ _ step
  have same := congrArg (fun x : Routes.Tape.Balance × Transfer.Result => x.2.successor) eq
  dsimp only [figures] at same
  refine ⟨(barred_iff ..).mpr ⟨c.1,rfl⟩,step,r,q,?_,?_,?_⟩
  · rw [←key,←same,id]; rfl
  · rw [←same]
  rw [←same]

end Dogma.Personal.Transfer.Heirs.History
