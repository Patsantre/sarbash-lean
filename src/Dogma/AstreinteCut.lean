import Dogma.AstreinteCutLedger



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Cut
open Preserve (Matter Original Report omit)
variable {α : Type}



def prepare (m : Matter) (r : Record) :=
  let q := view r m.t
  (unify (past m) q.delivered).map (fun a => (a,attach q a))

def Prepared (m : Matter) (r : Record) (a : Matter) (q : Record) :=
  Unified (past m) (view r m.t).delivered a ∧ q=attach (view r m.t) a

theorem prepared (m r a q) : prepare m r=some (a,q) ↔ Prepared m r a q := by
  cases k : unify (past m) (view r m.t).delivered <;>
    simp [prepare,Prepared,←unified,k] <;> rintro rfl <;> exact eq_comm

theorem facts (m r a q) (g : Prepared m r a q) :
    a.i=m.i ∧ a.deadline=m.deadline ∧ a.t=m.t ∧
    q.x.case.suit=suitAt r.x.case.suit m.t ∧ q.x.case.date=r.x.case.date ∧
    q.x.case.number=r.x.case.number ∧ q.delivered.map Receipt.e=a.given ∧ Original a := by
  obtain ⟨h,rfl⟩ := g
  have e := h.2.2.1
  exact ⟨by rw [e]; rfl,by rw [e]; rfl,by rw [e]; rfl,rfl,rfl,rfl,attached ..,h.2.2.2⟩

theorem receiptSource (m r a q e) (g : Prepared m r a q) :
    q.delivered.map Receipt.e=some e ↔ Source m r.delivered e ∧ e.time.through m.t=true := by
  rw [(facts _ _ _ _ g).2.2.2.2.2.2.1,g.1.2.1,seenSource]

theorem fromCash (m r a q e) (g : Prepared m r a q) (i : e∈m.cash) :
    q.delivered.map Receipt.e=some e ↔
    e.time.through m.t=true ∧ Qualifies m.i.debt e := by
  rw [(facts _ _ _ _ g).2.2.2.2.2.2.1]
  constructor
  · intro h
    have j := (seenSource ..).mp ((g.1.2.1 e).mp h)
    exact ⟨j.2,(mainRow _ _ _ e g.1 ((seenCash ..).mpr ⟨i,j.2⟩)).mp h⟩
  · rintro ⟨h,k⟩
    exact (g.1.2.1 e).mpr ((seenSource ..).mpr ⟨.inr (.inr ⟨i,k⟩),h⟩)

theorem noDouble (m r a q) (g : Prepared m r a q) (e f)
    (i : e∈m.cash) (j : f∈m.cash) (p : e.time.through m.t=true)
    (s : f.time.through m.t=true) (k : e.uid=f.uid) : e=f :=
  Trace.unique_id g.1.1.1 ((seenCash ..).mpr ⟨i,p⟩) ((seenCash ..).mpr ⟨j,s⟩) k



def connects (a : Matter) (s : Suit) (u : Moment) :=
  Preserve.order a (reset s) u && alive s u && dates s a.given

def Linked (a : Matter) (s : Suit) (u : Moment) :=
  s.obligation=a.i.debt ∧ s.due=a.deadline ∧ a.i.event.through u=true ∧ u.through a.t=true ∧
  (∀ e,a.given=some e → u.earlier e.time=true) ∧
  (∀ d,s.completed=some d → u.earlier d=true) ∧
  (∀ d,s.closed=some d → u.earlier d=true) ∧ Agree s a.given

theorem linked (a s u) : connects a s u=true ↔ Linked a s u := by
  simp [connects,Linked,Preserve.linked,Preserve.Linked,reset,alive_iff,dates_iff,and_assoc]


def order (m : Matter) (s : Suit) (u : Moment) :=
  (unify (past m) none).any (fun a => connects a (suitAt s m.t) u)

theorem ordered (m s u) : order m s u=true ↔
    ∃ a,Unified (past m) none a ∧ Linked a (suitAt s m.t) u := by
  cases k : unify (past m) none <;> simp [order,Option.any,←unified,k,linked]

def filed (w : Reading) (m : Matter) (s : Suit) (u : Moment) :=
  order m s u && admits w.policy (suitAt s m.t) u

theorem filing (w m s u) : filed w m s u=true ↔
    (∃ a,Unified (past m) none a ∧ Linked a (suitAt s m.t) u) ∧
    Eligible w.policy (suitAt s m.t) u := by
  rw [filed,Bool.and_eq_true,ordered,admits_iff]

theorem futureOrder (w m s u d) (h : m.t.earlier d=true) :
    order m (ending s (some d)) u=order m (ending s none) u ∧
    filed w m (ending s (some d)) u=filed w m (ending s none) u := by
  simp only [filed,order,futureSuit _ _ _ h,and_self]

abbrev State := Bool × Bool × Option ModeOfReceipt × Nat
def audit (w : Reading) (a : Matter) (q : Record) : Option (State × Account) := do
  if connects a q.x.case.suit q.x.case.date then
    let v ← inspect w q a.t
    let z ← bill q a.t a.cash
    return (v,z)
  else none

def Decision (w : Reading) (a : Matter) (q : Record) (v : State) (z : Account) :=
  Linked a q.x.case.suit q.x.case.date ∧
  Ready w q a.t ∧ finalAt q a.t=v.1 ∧ waiting q a.t=v.2.1 ∧ method q a.t=v.2.2.1 ∧
  (∃ u,Boundary q a.t u ∧ ∃ k,OpenDays (plain q) u k ∧ q.award*k=v.2.2.2) ∧
  Bill q a.t a.cash z

theorem decision (w a q v z) : audit w a q=some (v,z) ↔ Decision w a q v z := by
  obtain ⟨f,b,m,n⟩ := v
  cases k : connects a q.x.case.suit q.x.case.date <;>
    simp [audit,k,Decision,←linked,bind,Option.bind_eq_some,pure,observed,account,and_assoc]



def run (w : Reading) (m : Matter) (r : Record) :=
  (prepare m r).bind (fun p => audit w p.1 p.2)

theorem result (w m r v z) : run w m r=some (v,z) ↔
    ∃ a q,Prepared m r a q ∧ Decision w a q v z := by
  simp only [run,Option.bind_eq_some,decision,←prepared]
  exact ⟨fun ⟨⟨a,q⟩,h,k⟩ => ⟨a,q,h,k⟩,fun ⟨a,q,h,k⟩ => ⟨(a,q),h,k⟩⟩

theorem stop (w m r v z a q d) (g : Prepared m r a q)
    (h : run w m r=some (v,z)) (e : Ends q d) (u : d.through a.t=true) :
    v.2.1=false ∧ v.2.2.1=method q d ∧ v.2.2.2=accrued q d ∧
    z.openAmount+z.credited=accrued q d := by
  rw [run,(prepared ..).mpr g] at h
  have k := (decision ..).mp h
  obtain ⟨_,_,_,b,l,n,y⟩ := k
  obtain ⟨_,s,j,o⟩ := frozen q a.t d e u
  exact ⟨b.symm.trans j,l.symm.trans o,((formula ..).mpr n).symm.trans s,
    (credited _ _ _ _ y).2.1.trans s⟩

inductive Stage where
  | ordinary
  | filed (date : Moment)
  | decided

def hear (w : Reading) (a : Matter) (q : Record) : Stage → Option Report
  | .ordinary => some .ordinary
  | .filed u =>
    if connects a q.x.case.suit u && admits w.policy q.x.case.suit u then some .filed else none
  | .decided => (audit w a q).map (fun p => .decided p.2)

def Compatible (w : Reading) (a : Matter) (q : Record) : Stage → Report → Prop
  | .ordinary,y => y=.ordinary
  | .filed u,y => Linked a q.x.case.suit u ∧ Eligible w.policy q.x.case.suit u ∧ y=.filed
  | .decided,y => ∃ v z,Decision w a q v z ∧ y=.decided z

theorem heard (w a q s y) : hear w a q s=some y ↔ Compatible w a q s y := by
  cases s with
  | ordinary => simp [hear,Compatible,eq_comm]
  | filed u =>
    simp [hear,Compatible,linked,admits_iff,and_assoc]
    intros
    exact eq_comm
  | decided =>
    cases h : audit w a q with
    | none => simp [hear,Compatible,←decision,h]
    | some p =>
      cases p
      simp [hear,Compatible,←decision,h,eq_comm,and_assoc]

def join (w : Reading) (alt : Matter → List α) (m : Matter) (r : Record) (s : Stage) :=
  (prepare m r).toList.bind fun p =>
    (hear w p.1 p.2 s).toList.bind fun y => (alt p.1).map (fun x => (y,x))

theorem member {β : Type} (o : Option β) (y : β) : y∈o.toList ↔ o=some y := by
  cases o <;> simp [eq_comm]

theorem paths (w) (alt : Matter → List α) (m r s y x) :
    (y,x) ∈ join w alt m r s ↔
    ∃ a q,Prepared m r a q ∧ Compatible w a q s y ∧ x∈alt a := by
  simp only [join,Joint.collect,member,List.mem_map,Prod.mk.injEq,←prepared,←heard]
  constructor
  · rintro ⟨⟨a,q⟩,g,_,k,_,j,rfl,rfl⟩
    exact ⟨a,q,g,k,j⟩
  · rintro ⟨a,q,g,k,j⟩
    exact ⟨(a,q),g,y,k,x,j,rfl,rfl⟩

theorem sameHistory (w) (alt : Matter → List α) (m r a q s y x)
    (g : Prepared m r a q) :
    (y,x)∈join w alt m r s ↔ Compatible w a q s y ∧ x∈alt a := by
  simp only [join,(prepared ..).mpr g,Joint.collect,member,Option.some.injEq,
    exists_eq_left',List.mem_map,Prod.mk.injEq,←heard]
  constructor
  · rintro ⟨_,k,_,j,rfl,rfl⟩
    exact ⟨k,j⟩
  · rintro ⟨k,j⟩
    exact ⟨y,k,x,j,rfl,rfl⟩

theorem unchanged (w) (alt : Matter → List α) (m r a q s y x)
    (g : Prepared m r a q) (k : Compatible w a q s y) :
    (y,x)∈join w alt m r s ↔ (Report.ordinary,x)∈join w alt m r .ordinary := by
  rw [sameHistory _ _ _ _ _ _ _ _ _ g,sameHistory _ _ _ _ _ _ _ _ _ g]
  simp only [k,show Compatible w a q .ordinary .ordinary from rfl]

def jointly (w : Reading) (alt : Matter → List α) (m : Matter) (r : Record) :=
  (prepare m r).toList.bind fun p =>
    (audit w p.1 p.2).toList.bind fun v => (alt p.1).map (fun x => (v.2,x))

theorem together (w) (alt : Matter → List α) (m r z x) :
    (z,x)∈jointly w alt m r ↔
    ∃ a q v,Prepared m r a q ∧ Decision w a q v z ∧ x∈alt a := by
  simp only [jointly,Joint.collect,member,List.mem_map,Prod.mk.injEq,←prepared,←decision]
  constructor
  · rintro ⟨⟨a,q⟩,g,⟨v,z'⟩,k,_,j,u,rfl⟩
    change z'=z at u
    subst z'
    exact ⟨a,q,v,g,k,j⟩
  · rintro ⟨a,q,v,g,k,j⟩
    exact ⟨(a,q),g,(v,z),k,x,j,rfl,rfl⟩

theorem alongside (w) (alt : Matter → List α) (m r a q s y v z x)
    (g : Prepared m r a q) (d : Decision w a q v z) (k : Compatible w a q s y) :
    (z,x)∈jointly w alt m r ↔ (y,x)∈join w alt m r s := by
  rw [sameHistory _ _ _ _ _ _ _ _ _ g]
  simp [jointly,(prepared ..).mpr g,(decision ..).mpr d,k,List.mem_map]

def damages (w : Reading) (m : Matter) (r : Record) (x : Loss) (g : Evidence) :=
  if x.id=r.x.case.number ∨ x.id=m.i.debt.key then []
  else jointly w (Preserve.ordinary x g) m r

theorem retained (w m r x g z b) : (z,b)∈damages w m r x g ↔
    x.id≠r.x.case.number ∧ x.id≠m.i.debt.key ∧
    ∃ a q v,Prepared m r a q ∧ Decision w a q v z ∧
      ∃ l,g.allows l=true ∧ Redress.demand a.i a.t x l (omit (title q a.t) a.cash)=b := by
  by_cases h : x.id=r.x.case.number ∨ x.id=m.i.debt.key
  · rcases h with h|h <;> simp [damages,h]
  have k := not_or.mp h
  rw [damages,if_neg h,together]
  simp only [Ne,k.1,k.2,not_false_eq_true,true_and,Preserve.ordinary,
    List.mem_map,Evidence.option_iff]
  apply exists_congr
  intro a
  apply exists_congr
  intro q
  apply exists_congr
  intro v
  apply and_congr_right
  intro f
  have i : x.id≠q.x.case.number := by rw [(facts _ _ _ _ f).2.2.2.2.2.1]; exact k.1
  simp only [losses a q x _ f.1.2.2.2 i]



theorem equivalentAnswers (w) (alt : Matter → List α) (m r u s) (h : prepare m r=prepare u s) :
    run w m r=run w u s ∧ jointly w alt m r=jointly w alt u s ∧
    ∀ v,join w alt m r v=join w alt u s v := by
  simp only [run,jointly,join,h,and_self,implies_true]

theorem cut (m r u s) (p : past m=past u) (v : view r m.t=view s u.t) :
    prepare m r=prepare u s := by
  simp only [prepare,p,v]

theorem futureClosed (w) (alt : Matter → List α) (m r d) (h : m.t.earlier d=true) :
    run w m (closing r (some d))=run w m (closing r none) ∧
    jointly w alt m (closing r (some d))=jointly w alt m (closing r none) ∧
    ∀ v,join w alt m (closing r (some d)) v=join w alt m (closing r none) v :=
  equivalentAnswers w alt _ _ _ _ (cut _ _ _ _ rfl (futureView r d m.t h))

theorem futurePaid (w) (alt : Matter → List α) (m : Matter) (r : Record) (xs : Cash)
    (h : ∀ e∈xs,m.t.earlier e.time=true) :
    run w {m with cash := m.cash++xs} r=run w m r ∧
    jointly w alt {m with cash := m.cash++xs} r=jointly w alt m r ∧
    ∀ v,join w alt {m with cash := m.cash++xs} r v=join w alt m r v :=
  equivalentAnswers w alt _ _ _ _ (cut _ _ _ _ (unseen m xs h) rfl)

theorem futureDelivered (m : Matter) (r : Record) (y : Receipt) (h : m.t.earlier y.e.time=true) :
    prepare m {r with delivered := some y}=prepare m (plain r) :=
  cut _ _ _ _ rfl (futureReceipt _ _ _ h)

theorem futureGiven (m : Matter) (r : Record) (e : Entry) (h : m.t.earlier e.time=true) :
    prepare {m with given := some e} r=prepare {m with given := none} r := by
  refine cut _ _ _ _ ?_ rfl
  simp [past,Option.filter,hidden _ _ h]

def rest (m : Matter) : Matter := {m with cash := omit m.i.debt m.cash}

theorem pastRest (m) : past (rest m)=rest (past m) := by
  have commute (xs : Cash) : (omit m.i.debt xs).filter (fun e => e.time.through m.t)=
      omit m.i.debt (xs.filter (fun e => e.time.through m.t)) := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      cases g : m.i.debt.direct e <;> cases k : e.time.through m.t <;>
        simp [omit,List.filter,g,k] at ih ⊢ <;> exact ih
  simp [rest,past,commute]




theorem representations (m : Matter) (r : Record) (e : Entry) (rows : Rows (past m))
    (i : e∈m.cash) (t : e.time.through m.t=true) (g : Qualifies m.i.debt e)
    (one : ∀ f∈(past m).cash,Qualifies m.i.debt f → f=e) :
    let d := {r with delivered := some ⟨e,.voluntary⟩}
    prepare m (plain r)=prepare m d ∧ prepare m (plain r)=prepare (rest m) d := by
  let y : Receipt := ⟨e,.voluntary⟩
  let d := {r with delivered := some y}
  have h : (view d m.t).delivered=some y := (filtered (some y) (fun z => z.e.time.through m.t) y).mpr ⟨rfl,t⟩
  have k : (view (plain r) m.t).delivered=none := rfl
  have a (b : Matter) : attach (view d m.t) b=attach (view (plain r) m.t) b := by
    simp only [attach,h,k]
    rfl
  have b := (seenCash ..).mpr ⟨i,t⟩
  have j : unify (past m) none=unify (past m) (some y) := mirror _ _ _ b g rfl
  have l : unify (past m) none=unify (rest (past m)) (some y) :=
    transfer (past m) y rows b g one
  change prepare m (plain r)=prepare m d ∧ prepare m (plain r)=prepare (rest m) d
  constructor
  · simp only [prepare,h,k,j,a]
  · simp only [prepare,show (rest m).t=m.t from rfl,pastRest,h,k,l,a]

theorem cashStops (w m r v z e) (h : run w m r=some (v,z))
    (i : e∈m.cash) (t : e.time.through m.t=true) (g : Qualifies m.i.debt e) :
    ∃ a q,Prepared m r a q ∧ q.delivered.map Receipt.e=some e ∧
      v.2.1=false ∧ v.2.2.2=accrued q e.time ∧ z.openAmount+z.credited=accrued q e.time := by
  obtain ⟨a,q,p,_⟩ := (result ..).mp h
  have d := (fromCash _ _ _ _ _ p i).mpr ⟨t,g⟩
  have endAt : Ends q e.time := by
    right
    right
    cases k : q.delivered with
    | none => simp [k] at d
    | some y =>
      simp [k] at d
      exact ⟨y,rfl,by rw [d]⟩
  have u : e.time.through a.t=true := by rw [(facts _ _ _ _ p).2.2.1]; exact t
  obtain ⟨b,_,c,f⟩ := stop _ _ _ _ _ _ _ _ p h endAt u
  exact ⟨a,q,p,d,b,c,f⟩


def EndFact (m : Matter) (r : Record) (d : Moment) :=
  r.x.case.suit.closed=some d ∨ r.x.case.suit.completed=some d ∨
  ∃ e,Source m r.delivered e ∧ e.time=d

theorem ends (m r a q d) (g : Prepared m r a q) :
    Ends q d ↔ EndFact m r d ∧ d.through m.t=true := by
  have f := (facts _ _ _ _ g).2.2.2.1
  have e : (∃ y,q.delivered=some y ∧ y.e.time=d) ↔
      (∃ x,Source m r.delivered x ∧ x.time=d) ∧ d.through m.t=true := by
    constructor
    · rintro ⟨y,k,rfl⟩
      have j := (receiptSource _ _ _ _ y.e g).mp (by simp [k])
      exact ⟨⟨y.e,j.1,rfl⟩,j.2⟩
    · rintro ⟨⟨x,u,rfl⟩,v⟩
      have j := (receiptSource _ _ _ _ x g).mpr ⟨u,v⟩
      cases k : q.delivered with
      | none => simp [k] at j
      | some y =>
        simp [k] at j
        exact ⟨y,rfl,by rw [j]⟩
  simp only [Ends,EndFact,e,f,suitAt,untilAt,filtered,or_and_right]

theorem expectation (w m r v z) (h : run w m r=some (v,z)) :
    v.2.1=true ↔ (∃ u,r.effective=some u ∧ u.through m.t=true) ∧
      ∀ d,EndFact m r d → m.t.earlier d=true := by
  obtain ⟨a,q,p,k⟩ := (result ..).mp h
  have c := (facts _ _ _ _ p).2.2.1
  have f : finalAt q m.t=finalAt r m.t := by
    rw [p.2]
    exact sameForce r m.t m.t (reflTime _)
  rw [←k.2.2.2.1,c,waits,←finality,f,finality]
  apply and_congr_right
  intro _
  constructor
  · intro u d e
    by_cases j : d.through m.t=true
    · exact u _ ((ends _ _ _ _ d p).mpr ⟨e,j⟩)
    rw [Moment.through_iff] at j
    rw [Moment.before_iff]
    omega
  · exact fun u d e => u _ ((ends _ _ _ _ d p).mp e).1




theorem exactEnd (w m r v z d) (h : run w m r=some (v,z))
    (e : EndFact m r d) (u : d.through m.t=true)
    (firstEnd : ∀ f,EndFact m r f → d.through f=true) :
    v.2.1=false ∧ v.2.2.2=due (plain r) d ∧ z.credited+z.openAmount=due (plain r) d := by
  obtain ⟨a,q,p,k⟩ := (result ..).mp h
  have c := (facts _ _ _ _ p).2.2.1
  have j := (ends _ _ _ _ d p).mpr ⟨e,u⟩
  have b : limit q a.t=d := (endpoint ..).mpr
    ⟨by rw [c]; exact u,fun f l => firstEnd f ((ends _ _ _ _ f p).mp l).1,.inr j⟩
  have f : finalAt (plain q) d=finalAt (plain r) d := by
    rw [p.2]
    exact sameForce r m.t d u
  have y : accrued q a.t=due (plain r) d := by
    rw [accrued,b]
    simp only [due,periods,f]
    rw [p.2]
    rfl
  obtain ⟨_,_,_,l,_,n,s⟩ := k
  have o := (frozen q a.t d j (by rw [c]; exact u)).2.2.1
  exact ⟨l.symm.trans o,((formula ..).mpr n).symm.trans y,
    (Nat.add_comm ..).trans ((credited _ _ _ _ s).2.1.trans y)⟩



theorem oldEnd (r t) (c : r.x.case.suit.closed=none) (d : r.x.case.suit.completed=none) :
    limit r t=endTime r t ∧ method r t=receiptAt r t ∧ waiting r t=openAt r t := by
  cases g : r.delivered with
  | none => simp [limit,cap,untilAt,endTime,method,waiting,alive,Option.all,c,d,g,Option.filter]
  | some y =>
    cases k : y.e.time.through t <;>
      simp [limit,cap,untilAt,endTime,method,waiting,alive,Option.all,c,d,g,Option.filter,
        receiptAt,reflTime,k]

theorem oldAmount (p c r u) (h : Execution.Execution p c r u) (t) :
    accrued r t=due r t := by
  have e := (oldEnd r t h.2.2.2.1 h.2.2.1).1
  have a : (endTime r t).through t=true := e ▸ (first r t).1
  have k : finalAt (plain r) (endTime r t)=finalAt r (endTime r t) := rfl
  have v : endTime (plain r) (endTime r t)=endTime r t := rfl
  by_cases g : finalAt r (endTime r t)=true
  · obtain ⟨f,l,m⟩ := (finality ..).mp g
    have j := (finality r t).mpr ⟨f,l,leTrans m a⟩
    simp only [accrued,e,due,periods,k,v,g,j]
    rfl
  · have z : due r t=0 := by
      by_cases pos : 0<due r t
      · obtain ⟨n,f,b⟩ := (late ..).mp pos
        obtain ⟨x,y,_⟩ := (finality ..).mp f
        have startOK := (h.2.2.2.2.2.1 x y).2.resolve_left (Nat.ne_of_gt n)
        have le : (start r).through (endTime r t)=true := by
          rcases b with ⟨_,w⟩|⟨_,w⟩
          · simp [Moment.through,w]
          · exact (Moment.through_iff ..).mpr (.inl w)
        exact (g ((finality ..).mpr ⟨x,y,leTrans startOK le⟩)).elim
      omega
    simp [accrued,e,due,periods,k,g] at z ⊢
    exact z.symm

theorem resetEq (x : Suit) (a : x.closed=none) (b : x.completed=none) : reset x=x := by
  cases x
  simp [reset] at a b ⊢
  simp [a,b]

theorem legacy (w r t) (s : view r t=r) (c : r.x.case.suit.closed=none)
    (d : r.x.case.suit.completed=none) (allow : feeOK w r=true) :
    examine w r t=Execution.examine w.policy w.criterion r t := by
  have u : bench r=r := by rw [bench,resetEq _ c d]; rfl
  have j : ready w r t=Execution.accepted w.policy w.criterion r t := by
    simp [ready,u,allow,alive,dates,c,d,Option.all]
  obtain ⟨_,a,b⟩ := oldEnd r t c d
  simp only [examine,s,inspect,Execution.examine,j,a,b]
  cases g : Execution.accepted w.policy w.criterion r t with
  | false => rfl
  | true => rw [oldAmount _ _ _ _ ((Execution.valid ..).mp g) t]

theorem noMain (b : Bond) (xs : Cash) (h : ∀ e∈xs,¬Qualifies b e) : omit b xs=xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have n : b.direct e=false := by
      rw [←Bool.not_eq_true,direct_iff]
      exact h _ (List.mem_cons_self ..)
    have j := ih (fun y i => h y (List.mem_cons_of_mem _ i))
    simp [omit,List.filter,n] at j ⊢
    exact j

theorem oldBook (m r) (p : past m=m) (v : view r m.t=r) (a : Original m)
    (g : m.given=r.delivered.map Receipt.e) (n : ∀ e∈m.cash,¬Qualifies m.i.debt e) :
    prepare m r=some (m,r) := by
  rw [prepared,Prepared,p,v]
  refine ⟨⟨⟨a.2.2.2.1,fun e i => (a.2.2.2.2.1 e i).1⟩,?_,?_,a⟩,?_⟩
  · intro e
    constructor
    · exact Or.inl
    · rintro (j|j|⟨k,j⟩)
      · exact j
      · exact g.trans j
      · exact (n _ k j).elim
  · simp [tell,noMain _ _ n]
  · cases k : r.delivered <;> simp [attach,g,k] <;> rw [←k]

theorem oldTitle (p c r u) (h : Execution.Execution p c r u) (t) : title r t=duty r t := by
  rw [title,oldAmount _ _ _ _ h t]
  rfl

theorem oldChecks (p c r m) (h : Execution.Execution p c r m.t)
    (a : Original m) (g : m.given=r.delivered.map Receipt.e) (s : past m=m) :
    funded r m.t m.cash=sound r m.t m.cash := by
  have x := oldTitle _ _ _ _ h m.t
  have seen (e) (i : e∈m.cash) : e.time.through m.t=true :=
    ((seenCash m e).mp (by rw [s];exact i)).2
  have sep (e) (i : e∈m.cash) : r.delivered.all (fun y =>
      !y.e.time.through m.t || (y.e.uid != e.uid && y.e.time != e.time))=true := by
    cases k : r.delivered with
    | none => rfl
    | some y =>
      have j : m.given=some y.e := by rw [g,k]; rfl
      have l := (a.2.2.2.2.2 _ j).2.2.2 e i
      simp [Option.all,Ne.symm l.1,Ne.symm l.2]
  apply Bool.eq_iff_iff.mpr
  simp only [funded,sound,Bool.and_eq_true,(Trace.ordered_iff ..).mpr a.2.2.2.1,true_and,
    List.all_eq_true,oldAmount _ _ _ _ h,x]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro e
  apply forall_congr'
  intro i
  simp [seen e i,sep e i]

theorem legacyJoint (w) (alt : Matter → List α) (m r)
    (h : Execution.Execution w.policy w.criterion r m.t) (allow : feeOK w r=true)
    (p : past m=m) (v : view r m.t=r) (a : Original m)
    (g : m.given=r.delivered.map Receipt.e) (n : ∀ e∈m.cash,¬Qualifies m.i.debt e) :
    jointly w alt m r=Execution.jointly w.policy w.criterion alt m r := by
  have c := h.2.2.2.1
  have d := h.2.2.1
  have l : connects m r.x.case.suit r.x.case.date=Preserve.order m r.x.case.suit r.x.case.date := by
    simp [connects,resetEq _ c d,alive,dates,c,d,Option.all]
  have o : inspect w r m.t=Execution.examine w.policy w.criterion r m.t := by
    have j := legacy w r m.t v c d allow
    rwa [examine,v] at j
  have x := oldTitle _ _ _ _ h m.t
  have b := (Execution.valid ..).mpr h
  cases i : Preserve.order m r.x.case.suit r.x.case.date <;>
    cases j : sound r m.t m.cash <;>
    simp [jointly,oldBook _ _ p v a g n,audit,l,o,Execution.examine,Execution.jointly,
      (Preserve.original ..).mpr a,Execution.related,Execution.balanceAt,g,b,i,j,bill,
      oldChecks _ _ _ _ h a g p,x] <;> rfl

end Dogma.Redress.Nature.Choice.Act.Cut
