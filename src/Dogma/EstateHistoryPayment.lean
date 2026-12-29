import Dogma.EstateHistory



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.History
open Promise Routes.Tape

def qualified (h : Input) :=
  barred h (target h) && books h && h.cover.guaranty.route == .solidary &&
  Promise.Death.state h.main.source h.notice h.cut == .established .estate &&
  Promise.Receipts.matchesDebt h.main.source h.currency h.cut (earlier h) &&
  (earlier h).all (fun p => p.time.earlier h.notice.event.happened)

def Current (h : Input) :=
  Linked h ∧ Books h ∧ h.cover.guaranty.route = .solidary ∧
  Promise.Death.state h.main.source h.notice h.cut = .established .estate ∧
  Promise.Receipts.History h.main.source h.currency h.cut (earlier h) ∧
  ∀ p ∈ earlier h, p.time.earlier h.notice.event.happened = true

theorem qualified_iff (h) : qualified h = true ↔ Current h := by
  simp only [qualified,Current,Bool.and_eq_true,barred_iff,books_iff,beq_iff_eq,
    Promise.Receipts.check,List.all_eq_true,and_assoc,eq_self,true_and]

def ask (h : Input) := if qualified h then recover h.cover (net h) h.cut else none
def maximum (h : Input) := amount (prepare h.cover (net h) h.cut) (net h).due

def Fits (h : Input) (n : Nat) :=
  fromDebtor h + (prior h).here + n ≤ h.main.source.debt.units ∧
  ∀ l, h.cover.guaranty.totalPaymentLimit = some l → h.cover.spent + n ≤ l

theorem fits_iff (h n) (k : Books h) : n ≤ maximum h ↔ Fits h n := by
  have sum := (settled h k).1
  have cap := (settled h k).2.2
  cases e : h.cover.guaranty.totalPaymentLimit with
  | none => simp [maximum,amount,prepare,Fits,e]; omega
  | some l =>
    have spent := cap l e
    simp [maximum,amount,prepare,Fits,e]
    omega

theorem greatest (h n) (k : Books h) :
    n = maximum h ↔ Fits h n ∧ ¬ Fits h (n+1) := by
  rw [←fits_iff h n k,←fits_iff h (n+1) k]
  omega

def Writ (h : Input) (n : Nat) : Suit :=
  ⟨h.cover.guaranty.creditor,h.cover.guaranty.surety,h.cover.guaranty.id,
   h.main.source.debt.key,.money h.currency,n⟩

theorem ask_iff (h r) : ask h = some r ↔
    Current h ∧ Within h.cover (net h) h.cut ∧ 0 < maximum h ∧ r = Writ h (maximum h) := by
  cases k : qualified h <;> simp [ask,k,←qualified_iff,recover_iff]
  intro _; rfl

theorem demand_iff (h r) : ask h = some r ↔
    Current h ∧ Within h.cover (net h) h.cut ∧ 0 < r.qty ∧ r = Writ h r.qty ∧
      Fits h r.qty ∧ ¬ Fits h (r.qty+1) := by
  rw [ask_iff]
  constructor
  · rintro ⟨c,v,p,rfl⟩
    exact ⟨c,v,p,rfl,(greatest h _ c.2.1).mp rfl⟩
  rintro ⟨c,v,p,a,m⟩
  have eq := (greatest h _ c.2.1).mpr m
  exact ⟨c,v,eq ▸ p,a.trans (congrArg (Writ h) eq)⟩

theorem ownLimit (h) (l) (cap : h.cover.guaranty.totalPaymentLimit = some l) :
    maximum h = min (h.main.source.debt.units - (fromDebtor h + (prior h).here))
      (l - h.cover.spent) := by
  simp only [maximum,amount,prepare,cap,due,Option.map,Option.getD]

theorem unlimited (h) (cap : h.cover.guaranty.totalPaymentLimit = none) :
    maximum h = h.main.source.debt.units - (fromDebtor h + (prior h).here) := by
  simp [maximum,amount,prepare,cap,due]



def agrees (h : Input) (x : DebtBalance) :=
  x.file == h.main.source && x.principal == h.main.source.debt &&
  x.currency == h.currency && x.component == .principal && x.due == (net h).due

theorem agrees_iff (h x) (ok : Books h) : agrees h x = true ↔
    x.file = h.main.source ∧ x.principal = h.main.source.debt ∧
    x.currency = h.currency ∧ x.component = .principal ∧
    fromDebtor h + (prior h).here + x.due = h.main.source.debt.units := by
  have s := (settled h ok).1
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,and_assoc,←s,Nat.add_left_cancel_iff]


def figures (x : DebtBalance) (d : Replacement.Attributes) (e : Item Delivery) (r : Suit) :
    Balance × Transfer.Result :=
  let q := min r.qty e.what.units
  (⟨⟨x.due-q,r.qty-q⟩,0,e.what.units-q⟩,
   ⟨x.due-q,{x.principal with creditor := r.p, units := q},d,e.time⟩)

def Proper (c : Cover) (x : DebtBalance) (d : Replacement.Attributes)
    (a t : Moment) (e : Item Delivery) (r : Suit) :=
  Single.ordered x d e t = true ∧ c.guaranty.route = .solidary ∧
  x.component = .principal ∧ r.instrument ≠ x.principal.key ∧
  valid c x r a (Single.post e) = true

theorem necessary (c x d a t e w z) (ok : Single.process c x d a t e = some (w,z)) :
    ∃ r, recover c x a = some r ∧ Proper c x d a t e r := by
  obtain ⟨order,go,_⟩ := (Single.trace ..).mp ok
  obtain ⟨r,q,s,f,l,_,_,all,_⟩ := (Routes.Tape.permitted ..).mp go
  refine ⟨r,q,order,s,f,l,all _ ?_⟩
  have time := (Bool.and_eq_true ..).mp order
  simp [window,Single.post,time.1]


theorem sufficient (c x d a t e r) (rc : recover c x a = some r)
    (actual : Proper c x d a t e r) :
    Single.process c x d a t e = some (figures x d e r) := by
  obtain ⟨ord,sol,comp,diff,doc⟩ := actual
  have time := ((Bool.and_eq_true ..).mp ord).1
  have chk := doc
  simp only [valid,Routes.Tape.addressed,Single.post,Bond.direct,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,and_assoc] at chk
  obtain ⟨deal,after,active,_,_,key,who,payee,obj,pos⟩ := chk
  have upto : a.through t = true := by
    rw [Moment.before_iff] at after
    rw [Moment.through_iff] at time ⊢
    omega
  have snap : window t [Single.post e] = [Single.post e] := by
    simp [window,Single.post,time]
  let q := min r.qty e.what.units
  let w : Balance := ⟨⟨x.due-q,r.qty-q⟩,0,e.what.units-q⟩
  let z : Transfer.Result := ⟨x.due-q,{x.principal with creditor := r.p, units := q},d,e.time⟩
  change Single.process c x d a t e = some (w,z)
  have size : r.qty ≤ x.due := by
    rw [((recover_iff ..).mp rc).2.2]; exact Nat.min_le_left ..
  have low : q ≤ x.due := Nat.le_trans (Nat.min_le_left ..) size
  have full : x.due - w.debt.face = q := by simp only [w]; omega
  apply (Single.trace ..).mpr
  refine ⟨ord,(Routes.Tape.permitted ..).mpr ?_,(Transfer.together ..).mp
    ((title ..).mpr ⟨?_,?_⟩)⟩
  · refine ⟨r,rc,sol,comp,diff,upto,?_,?_,?_⟩
    · rw [snap]; exact .cons _ _ .nil (by simp)
    · rw [snap]; simp [doc]
    rw [posted,snap]
    refine .cons (y:=w) ?_ (.nil _)
    refine ⟨q,low,Nat.min_le_left ..,Nat.min_le_right ..,?_,?_⟩
    · by_cases le : r.qty ≤ e.what.units
      · exact Or.inr (Or.inl (Nat.min_eq_left le))
      exact Or.inr (Or.inr (Nat.min_eq_right (Nat.le_of_not_le le)))
    exact ⟨Nat.sub_add_cancel low,Nat.sub_add_cancel (Nat.min_le_left ..),rfl,
      (Nat.sub_add_cancel (Nat.min_le_right ..)).trans (Nat.zero_add _).symm⟩
  · obtain ⟨within,positive,id⟩ := (recover_iff ..).mp rc
    obtain ⟨f,_,_,_,effective,ident,_,_,basis,debt,cred,sc⟩ := within
    obtain ⟨act,asset,_⟩ := basis comp
    rw [←ident] at act asset debt cred sc
    have select := (selected c.guaranty x.principal).mpr ⟨debt,cred,sc⟩
    have d_ne : x.principal.debtor ≠ c.guaranty.surety := by rw [debt]; exact f.1
    have k_ne : x.principal.creditor ≠ c.guaranty.surety := by rw [cred]; exact f.2.1
    have kd : x.principal.creditor ≠ x.principal.debtor := by rw [cred,debt]; exact f.2.2.1
    have date : c.guaranty.effectiveFrom ≤ e.time.day := by
      rw [Moment.before_iff] at after
      omega
    have lim : r.qty = amount (prepare c x a) x.due := by rw [id]
    have openDebt : 0 < x.due := by omega
    have part : 0 < q ∧ q ≤ e.what.units := by simp only [q]; omega
    have cap : q ≤ remaining (Single.fund c x d e w) := by
      have room : r.qty ≤ remaining (Single.fund c x d e w) := by rw [lim]; exact Nat.min_le_right ..
      exact Nat.le_trans (Nat.min_le_left ..) room
    have exactPart : (Single.fund c x d e w).paid.attributed = q := full
    rw [id] at key who payee obj
    refine ⟨f,select,rfl,rfl,date,active,time,⟨rfl,rfl,rfl,rfl,k_ne,d_ne,kd⟩,
      openDebt,rfl,⟨rfl,rfl,Ne.symm d_ne⟩,
      ⟨key,rfl,deal,rfl,who,?_,?_,?_,?_⟩,?_,?_,⟨act,x.currency,asset⟩,rfl⟩
    · exact payee.trans cred.symm
    · exact obj.trans asset.symm
    · rw [exactPart]; exact part.1
    · rw [exactPart]; exact part.2
    · rw [exactPart]; exact cap
    rw [exactPart]; exact low
  · have person : r.p = c.guaranty.surety := by rw [((recover_iff ..).mp rc).2.2]
    simp only [made,basis,Single.fund,Single.record,Cession.count,full,Nat.min_eq_right low,
      z,person]

theorem document_iff (c x d a t e w z) :
    Single.process c x d a t e = some (w,z) ↔
      ∃ r, recover c x a = some r ∧ Proper c x d a t e r ∧ figures x d e r = (w,z) := by
  constructor
  · intro ok
    obtain ⟨r,p,k⟩ := necessary _ _ _ _ _ _ _ _ ok
    exact ⟨r,p,k,Option.some.inj ((sufficient _ _ _ _ _ _ _ p k).symm.trans ok)⟩
  rintro ⟨r,p,k,eq⟩
  rw [←eq]; exact sufficient _ _ _ _ _ _ _ p k



def clear (h : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  h.ordinary == .yes && Mortal.permits p .debtor .general && Mortal.permits p .creditor .singular &&
  k == h.main.source.debt.key && Residual.prior t h.direct == earlier h &&
  EventKeys.disjoint (earlier h) [e] && EventKeys.disjoint (cash h) [e]

def Clear (h : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  h.ordinary = .yes ∧ Mortal.permits p .debtor .general = true ∧ Mortal.permits p .creditor .singular = true ∧
  k = h.main.source.debt.key ∧ Residual.prior t h.direct = earlier h ∧
  (∀ x ∈ earlier h, x.uid ≠ e.uid) ∧ ∀ x ∈ cash h, x.uid ≠ e.uid

theorem clear_iff (h p t k e) : clear h p t k e = true ↔ Clear h p t k e := by
  simp [clear,Clear,and_assoc,EventKeys.disjoint_iff]

def move (h : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  if qualified h && clear h p t k e then
    Single.process h.cover (net h) h.main.terms h.cut t e
  else none

theorem recorded (h p t k e w z) : move h p t k e = some (w,z) ↔
    Current h ∧ Clear h p t k e ∧
    Single.process h.cover (net h) h.main.terms h.cut t e = some (w,z) := by
  cases a : qualified h <;> cases b : clear h p t k e <;>
    simp [move,←qualified_iff,←clear_iff,a,b]

theorem move_iff (h p t k e w z) : move h p t k e = some (w,z) ↔
    Clear h p t k e ∧ ∃ r, ask h = some r ∧
      Proper h.cover (net h) h.main.terms h.cut t e r ∧
      figures (net h) h.main.terms e r = (w,z) := by
  rw [recorded,document_iff]
  constructor
  · rintro ⟨c,l,r,rc,v,eq⟩
    exact ⟨l,r,by rw [ask,if_pos ((qualified_iff ..).mpr c)]; exact rc,v,eq⟩
  rintro ⟨l,r,a,v,eq⟩
  have c := ((ask_iff ..).mp a).1
  rw [ask,if_pos ((qualified_iff ..).mpr c)] at a
  exact ⟨c,l,r,a,v,eq⟩


theorem credited_iff (h p t k e n left extra) :
    (∃ w z, move h p t k e = some (w,z) ∧ z.successor.units = n ∧
      z.held = left ∧ w.excessP = extra) ↔
    Clear h p t k e ∧ Current h ∧ Within h.cover (net h) h.cut ∧ 0 < maximum h ∧
    Proper h.cover (net h) h.main.terms h.cut t e (Writ h (maximum h)) ∧
    n = min (maximum h) e.what.units ∧
    fromDebtor h + (prior h).here + n + left = h.main.source.debt.units ∧
    n + extra = e.what.units := by
  constructor
  · rintro ⟨w,z,run,rfl,rfl,rfl⟩
    obtain ⟨l,r,a,v,_⟩ := (move_iff ..).mp run
    obtain ⟨c,q,pos,rfl⟩ := (ask_iff ..).mp a
    have proc := ((recorded ..).mp run).2.2
    obtain ⟨_,_,_,_,_,sum,_,sz,_⟩ := Single.credited _ _ _ _ _ _ _ _ proc
    have old := (settled h c.2.1).1
    exact ⟨l,c,q,pos,v,Single.proceeds _ _ _ _ _ _ _ _ proc,by omega,sum⟩
  rintro ⟨l,c,q,pos,v,rfl,sz,b⟩
  have old := (settled h c.2.1).1
  refine ⟨_,_,(move_iff ..).mpr ⟨l,Writ h (maximum h),
    (ask_iff ..).mpr ⟨c,q,pos,rfl⟩,v,rfl⟩,rfl,?_,?_⟩
  · change (net h).due - min (maximum h) e.what.units = left
    omega
  change e.what.units - min (maximum h) e.what.units = extra
  omega

theorem conserved (h p t k e w z) (ok : move h p t k e = some (w,z)) :
    Received h.main.source.debt h.cut (earlier h) (fromDebtor h) ∧
    fromDebtor h + (prior h).here + z.successor.units + z.held = h.main.source.debt.units ∧
    h.cover.spent = (prior h).here + (prior h).other ∧
    (∀ l, h.cover.guaranty.totalPaymentLimit = some l → h.cover.spent + z.successor.units ≤ l) ∧
    z.successor.units + w.excessP = e.what.units ∧
    w.debt.free + z.successor.units = maximum h ∧ w.debt.face = z.held ∧ w.excessD = 0 := by
  obtain ⟨c,_,run⟩ := (recorded ..).mp ok
  obtain ⟨_,_,_,_,zero,ex,face,sz,rest⟩ := Single.credited _ _ _ _ _ _ _ _ run
  have old := (settled h c.2.1).1
  have bound : z.successor.units ≤ maximum h := by rw [maximum,←rest]; exact Nat.le_add_left ..
  obtain ⟨_,_,_,_,_,_,s,_⟩ := c.2.1
  exact ⟨(received_iff ..).mp rfl,by omega,s,((fits_iff _ _ c.2.1).mp bound).2,
    ex,rest,face.symm,zero⟩

theorem singleCapital (h p t k e w z) (ok : move h p t k e = some (w,z))
    (only : h.cover.guaranty.scope ≠ .allExistingAndFuture) :
    fromDebtor h + h.cover.spent + z.successor.units + z.held = h.main.source.debt.units ∧
    ¬ (fromDebtor h + h.cover.spent + z.successor.units + 1 ≤ h.main.source.debt.units ∧
       z.held = 0) := by
  have total := (conserved _ _ _ _ _ _ _ ok).2.1
  rw [(oneDebt _ ((recorded ..).mp ok).1.2.1 only).2]
  omega

theorem identifies (h p t k e w z) (ok : move h p t k e = some (w,z)) :
    e.what.forKey = h.cover.guaranty.id ∧ e.what.forKey ≠ k ∧
    e.what.giver = h.cover.guaranty.surety ∧ e.what.recipient = h.main.source.debt.creditor ∧
    z.successor = {h.main.source.debt with creditor := h.cover.guaranty.surety, units := z.successor.units} ∧ z.successor.key = k ∧
    z.terms = h.main.terms ∧ z.date = e.time ∧
    Law (Single.fund h.cover (net h) h.main.terms e w) t := by
  obtain ⟨_,⟨_,_,_,rfl,_⟩,run⟩ := (recorded ..).mp ok
  obtain ⟨id,apart,who,toK,_⟩ := Single.credited _ _ _ _ _ _ _ _ run
  obtain ⟨eq,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ run
  have law := ((title ..).mp ((Transfer.together ..).mpr ((Single.trace ..).mp run).2.2)).1
  have name := congrArg Bond.key eq
  exact ⟨id,apart,who,toK,eq,name,terms,date,law⟩

end Dogma.Personal.Transfer.Heirs.History
