import Dogma.AstreinteOther



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Cut

structure Reading where
  policy : Policy
  criterion : Criterion
  moneyFee : Bool

def reset (s : Suit) : Suit := {s with closed := none, completed := none}

def replaceSuit (r : Record) (s : Suit) : Record :=
  {r with x := {r.x with case := {r.x.case with suit := s}}}



def bench (r : Record) := replaceSuit r (reset r.x.case.suit)

def untilAt (t : Moment) (u : Option Moment) := u.filter (·.through t)
def suitAt (s : Suit) (t : Moment) : Suit :=
  {s with closed := untilAt t s.closed, completed := untilAt t s.completed}

def view (r : Record) (t : Moment) : Record :=
  {replaceSuit r (suitAt r.x.case.suit t) with
    effective := untilAt t r.effective
    delivered := r.delivered.filter (fun y => y.e.time.through t)
    forceAfter := untilAt t r.forceAfter}

def ending (s : Suit) (z : Option Moment) := {s with closed := z}
def closing (r : Record) (z : Option Moment) := replaceSuit r (ending r.x.case.suit z)

theorem hidden (u t : Moment) (h : t.earlier u=true) : u.through t=false := by
  rw [← Bool.not_eq_true,Moment.through_iff]
  rw [Moment.before_iff] at h
  omega

theorem futureSuit (s d t) (h : Moment.earlier t d=true) :
    suitAt (ending s (some d)) t=suitAt (ending s none) t := by
  simp [suitAt,ending,untilAt,Option.filter,hidden _ _ h]

theorem futureView (r d t) (h : Moment.earlier t d=true) :
    view (closing r (some d)) t=view (closing r none) t := by
  simp [view,closing,replaceSuit,futureSuit _ _ _ h]

theorem futureCompletion (r d t) (h : Moment.earlier t d=true) :
    view (replaceSuit r {r.x.case.suit with completed := some d}) t =
    view (replaceSuit r {r.x.case.suit with completed := none}) t := by
  simp [view,replaceSuit,suitAt,untilAt,Option.filter,hidden _ _ h]

theorem futureReceipt (r : Record) (y : Receipt) (t : Moment) (h : t.earlier y.e.time=true) :
    view {r with delivered := some y} t=view {r with delivered := none} t := by
  simp [view,replaceSuit,Option.filter,hidden _ _ h]

def cap (t : Moment) (z : Option Moment) := (untilAt t z).getD t

def limit (r : Record) (t : Moment) :=
  cap (cap (cap t r.x.case.suit.closed) r.x.case.suit.completed)
    (r.delivered.map (fun y => y.e.time))

def Ends (r : Record) (d : Moment) :=
  r.x.case.suit.closed=some d ∨ r.x.case.suit.completed=some d ∨
    ∃ y,r.delivered=some y ∧ y.e.time=d



def Boundary (r : Record) (t u : Moment) :=
  u.through t=true ∧ (∀ d,Ends r d → u.through d=true) ∧ (u=t ∨ Ends r u)

theorem reflTime (t : Moment) : t.through t=true := by simp [Moment.through]

theorem leTrans {a b c : Moment} (h : a.through b=true) (g : b.through c=true) :
    a.through c=true := by
  simp only [Moment.through_iff] at *
  omega

theorem capFacts (t z) :
    (cap t z).through t=true ∧ (∀ d,z=some d → (cap t z).through d=true) ∧
    (cap t z=t ∨ z=some (cap t z)) := by
  cases z with
  | none => simp [cap,untilAt,Option.filter,reflTime]
  | some d =>
    cases h : d.through t with
    | true => simp [cap,untilAt,Option.filter,h,reflTime]
    | false =>
      have k : t.through d=true := by
        rw [← Bool.not_eq_true,Moment.through_iff] at h
        rw [Moment.through_iff]
        omega
      simp [cap,untilAt,Option.filter,h,reflTime,k]

theorem first (r t) : Boundary r t (limit r t) := by
  have a := capFacts t r.x.case.suit.closed
  have b := capFacts (cap t r.x.case.suit.closed) r.x.case.suit.completed
  have c := capFacts (cap (cap t r.x.case.suit.closed) r.x.case.suit.completed)
    (r.delivered.map (fun y => y.e.time))
  refine ⟨leTrans c.1 (leTrans b.1 a.1),?_,?_⟩
  · rintro d (h|h|⟨y,h,rfl⟩)
    · exact leTrans c.1 (leTrans b.1 (a.2.1 d h))
    · exact leTrans c.1 (b.2.1 d h)
    · exact c.2.1 _ (by rw [h]; rfl)
  · unfold limit
    rcases c.2.2 with k|k
    · rw [k]
      rcases b.2.2 with j|j
      · rw [j]
        exact a.2.2.imp_right Or.inl
      · exact .inr (.inr (.inl j))
    · right
      right
      right
      cases e : r.delivered <;> simp [e] at k ⊢
      exact k

theorem endpoint (r t u) : limit r t=u ↔ Boundary r t u := by
  constructor
  · rintro rfl
    exact first r t
  · intro b
    have a := first r t
    have i : (limit r t).through u=true := b.2.2.elim (fun e => e.symm ▸ a.1) (a.2.1 u)
    have j : u.through (limit r t)=true := a.2.2.elim (fun e => e.symm ▸ b.1) (b.2.1 _)
    have anti (d k : Moment) (p : d.through k=true) (q : k.through d=true) : d=k := by
      cases d; cases k
      simp only [Moment.through_iff,Moment.mk.injEq] at *
      omega
    exact anti _ _ i j

def waiting (r : Record) (t : Moment) := openAt r t && alive r.x.case.suit t

theorem waits (r t) : waiting r t=true ↔
    (∃ u,r.effective=some u ∧ u.through t=true) ∧ ∀ d,Ends r d → t.earlier d=true := by
  rw [waiting,Bool.and_eq_true,expected,alive_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    refine ⟨a,?_⟩
    rintro k (h|h|⟨y,h,rfl⟩)
    · exact d _ h
    · exact c _ h
    · have j := b y h
      rw [← Bool.not_eq_true,Moment.through_iff] at j
      rw [Moment.before_iff]
      omega
  · rintro ⟨a,b⟩
    exact ⟨⟨a,fun y h => hidden _ _ (b _ (.inr (.inr ⟨y,h,rfl⟩)))⟩,
      fun _ h => b _ (.inr (.inl h)),fun _ h => b _ (.inl h)⟩


def method (r t) := receiptAt r (limit r t)
def plain (r : Record) := {r with delivered := none}
def accrued (r t) := due (plain r) (limit r t)

theorem method_iff (r t m) : method r t=some m ↔
    ∃ y,r.delivered=some y ∧ y.e.time.through t=true ∧
      (∀ d,Ends r d → y.e.time.through d=true) ∧ y.mode=m := by
  rw [method,actual]
  constructor
  · rintro ⟨y,a,b,c⟩
    have w := first r t
    exact ⟨y,a,leTrans b w.1,fun d h => leTrans b (w.2.1 d h),c⟩
  · rintro ⟨y,a,b,c,m⟩
    have j := (endpoint r t y.e.time).mpr ⟨b,c,.inr (.inr (.inr ⟨y,a,rfl⟩))⟩
    exact ⟨y,a,by rw [j]; exact reflTime _,m⟩

theorem formula (r t n) : accrued r t=n ↔
    ∃ u,Boundary r t u ∧ ∃ k,OpenDays (plain r) u k ∧ r.award*k=n := by
  simp only [accrued,←endpoint,exists_eq_left']
  exact owed ..

theorem perDay (r t u) (h : Boundary r t u) (p : r.x.case.scale=.perDay) :
    accrued r t=if finalAt r u then r.award*(u.day-r.x.case.start) else 0 := by
  rw [accrued,(endpoint ..).mpr h]
  cases g : finalAt r u <;> simp [due,periods,plain,endTime,p,Option.filter,finalAt] at g ⊢ <;> simp [g]

theorem once (r t u) (h : Boundary r t u) (p : r.x.case.scale=.single) :
    accrued r t=if finalAt r u && (start r).earlier u then r.award else 0 := by
  rw [accrued,(endpoint ..).mpr h]
  cases g : finalAt r u <;> cases q : (start r).earlier u <;>
    simp [due,periods,plain,endTime,Option.filter,p,finalAt,start] at g q ⊢ <;> simp [g,q]

theorem frozen (r t d) (h : Ends r d) (k : d.through t=true) :
    limit r t=limit r d ∧ accrued r t=accrued r d ∧ waiting r t=false ∧ method r t=method r d := by
  have j : limit r t=limit r d := by
    have a := first r d
    exact (endpoint ..).mpr ⟨leTrans a.1 k,a.2.1,.inr (a.2.2.elim (fun e => e.symm ▸ h) id)⟩
  have b : waiting r t=false := by
    rw [← Bool.not_eq_true,waits]
    exact fun z => by have c := hidden _ _ (z.2 _ h); simp [k] at c
  exact ⟨j,by rw [accrued,accrued,j],b,by rw [method,method,j]⟩

theorem filtered {α : Type} (o : Option α) (p : α → Bool) (x : α) :
    o.filter p=some x ↔ o=some x ∧ p x=true := by
  cases o with
  | none => simp [Option.filter]
  | some y =>
    by_cases h : y=x
    · subst y
      cases k : p x <;> simp [Option.filter,k]
    cases k : p y <;> simp [Option.filter,k,h]

theorem endsView (r t d) : Ends (view r t) d ↔ Ends r d ∧ d.through t=true := by
  simp only [Ends,view,replaceSuit,suitAt,untilAt,filtered]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨y,⟨a,b⟩,rfl⟩)
    · exact ⟨.inl a,b⟩
    · exact ⟨.inr (.inl a),b⟩
    · exact ⟨.inr (.inr ⟨y,a,rfl⟩),b⟩
  · rintro ⟨a|a|⟨y,a,rfl⟩,b⟩
    · exact .inl ⟨a,b⟩
    · exact .inr (.inl ⟨a,b⟩)
    · exact .inr (.inr ⟨y,⟨a,b⟩,rfl⟩)

theorem sameEnd (r t u) (h : Moment.through u t=true) :
    limit (view r t) u=limit r u := by
  have a := first r u
  refine (endpoint ..).mpr ⟨a.1,fun d g => a.2.1 d ((endsView ..).mp g).1,?_⟩
  exact a.2.2.imp_right (fun k => (endsView ..).mpr ⟨k,leTrans a.1 h⟩)

theorem sameForce (r t u) (h : Moment.through u t=true) :
    finalAt (view r t) u=finalAt r u := by
  apply Bool.eq_iff_iff.mpr
  simp only [finality,view,untilAt,filtered]
  exact ⟨fun ⟨d,⟨a,_⟩,b⟩ => ⟨d,a,b⟩,fun ⟨d,a,b⟩ => ⟨d,⟨a,leTrans b h⟩,b⟩⟩

theorem sameAccrued (r t u) (h : Moment.through u t=true) :
    accrued (view r t) u=accrued r u := by
  have f := sameForce r t _ (leTrans (first r u).1 h)
  change finalAt (plain (view r t)) (limit r u) = finalAt (plain r) (limit r u) at f
  unfold accrued
  rw [sameEnd _ _ _ h]
  simp only [due,periods,f]
  rfl

theorem sameWait (r t) : waiting (view r t) t=waiting r t := by
  apply Bool.eq_iff_iff.mpr
  simp only [waits,←finality,sameForce _ _ _ (reflTime _),endsView]
  apply and_congr_right
  intro _
  constructor
  · intro b d e
    by_cases k : d.through t=true
    · exact b _ ⟨e,k⟩
    rw [Moment.through_iff] at k
    rw [Moment.before_iff]
    omega
  · exact fun a d h => a d h.1

theorem sameMethod (r t) : method (view r t) t=method r t := by
  rw [method,method,sameEnd _ _ _ (reflTime _)]
  have h := (first r t).1
  change ((r.delivered.filter (fun y => y.e.time.through t)).filter
    (fun y => y.e.time.through (limit r t))).map Receipt.mode=receiptAt r (limit r t)
  cases a : r.delivered with
  | none => simp [receiptAt,a,Option.filter]
  | some y =>
    cases b : y.e.time.through (limit r t) with
    | true => simp [receiptAt,a,b,leTrans b h,Option.filter]
    | false => cases c : y.e.time.through t <;> simp [receiptAt,a,b,c,Option.filter]



def feeOK (w : Reading) (r : Record) :=
  w.moneyFee || r.award==0 || !Foreign.money r.x.case.suit.obligation.object

def dates (s : Suit) (e : Option (Item Delivery)) :=
  s.completed.all (fun d => e.all (fun y => y.time==d))

def Agree (s : Suit) (e : Option (Item Delivery)) :=
  ∀ d y,s.completed=some d → e=some y → y.time=d

theorem dates_iff (s e) : dates s e=true ↔ Agree s e := by
  cases x : s.completed <;> cases e <;> simp [dates,Agree,x,Option.all]

def ready (w : Reading) (r : Record) (t : Moment) :=
  Execution.accepted w.policy w.criterion (bench r) t && feeOK w r &&
    alive r.x.case.suit r.x.case.date && dates r.x.case.suit (r.delivered.map Receipt.e)

def Ready (w : Reading) (r : Record) (t : Moment) :=
  Execution.Execution w.policy w.criterion (bench r) t ∧
  (w.moneyFee=true ∨ r.award=0 ∨ Foreign.money r.x.case.suit.obligation.object=false) ∧
  (∀ d,r.x.case.suit.completed=some d → r.x.case.date.earlier d=true) ∧
  (∀ d,r.x.case.suit.closed=some d → r.x.case.date.earlier d=true) ∧
  Agree r.x.case.suit (r.delivered.map Receipt.e)

theorem valid (w r t) : ready w r t=true ↔ Ready w r t := by
  simp [ready,Ready,Execution.valid,feeOK,alive_iff,dates_iff,and_assoc,or_assoc]

def inspect (w r t) :=
  if ready w r t then some (finalAt r t,waiting r t,method r t,accrued r t) else none



def examine (w r t) := inspect w (view r t) t

theorem observed (w r t a b m n) : inspect w r t=some (a,b,m,n) ↔
    Ready w r t ∧ finalAt r t=a ∧ waiting r t=b ∧ method r t=m ∧
    ∃ u,Boundary r t u ∧ ∃ k,OpenDays (plain r) u k ∧ r.award*k=n := by
  simp [inspect,valid,←formula,and_assoc]

theorem observation (w r t a b m n) : examine w r t=some (a,b,m,n) ↔
    Ready w (view r t) t ∧ finalAt r t=a ∧ waiting r t=b ∧ method r t=m ∧
    ∃ u,Boundary r t u ∧ ∃ k,OpenDays (plain r) u k ∧ r.award*k=n := by
  simp only [examine,observed,←formula,sameEnd _ _ _ (reflTime _),
    sameWait,sameForce _ _ _ (reflTime _),sameMethod,sameAccrued _ _ _ (reflTime _)]

theorem awaiting (w r t) :
    (∃ n,examine w r t=some (true,true,none,n)) ↔ Ready w (view r t) t ∧
      (∃ u,r.effective=some u ∧ u.through t=true) ∧ ∀ d,Ends r d → t.earlier d=true := by
  constructor
  · rintro ⟨n,h⟩
    have g := (observation ..).mp h
    exact ⟨g.1,(waits ..).mp g.2.2.1⟩
  · rintro ⟨h,a,b⟩
    have k : method r t=none := by
      cases e : method r t with
      | none => rfl
      | some m =>
        obtain ⟨y,u,v,_⟩ := (method_iff ..).mp e
        have j := hidden _ _ (b _ (.inr (.inr ⟨y,u,rfl⟩)))
        simp [j] at v
    exact ⟨accrued r t,(observation ..).mpr ⟨h,(finality ..).mpr a,
      (waits ..).mpr ⟨a,b⟩,k,(formula ..).mp rfl⟩⟩

theorem future (w r t d) (h : Moment.earlier t d=true) :
    examine w (closing r (some d)) t=examine w (closing r none) t := by
  rw [examine,examine,futureView _ _ _ h]

theorem atEnd (w r d t a b m n) (e : Ends r d) (u : d.through t=true) :
    examine w r t=some (a,b,m,n) ↔
    Ready w (view r t) t ∧ finalAt r t=a ∧ false=b ∧ method r d=m ∧ accrued r d=n := by
  obtain ⟨_,h,j,k⟩ := frozen r t d e u
  rw [observation,←formula,h,j,k]

theorem voluntary (w r t a b m n) (ok : examine w r t=some (a,b,some m,n))
    (h : tangible r.x.case.suit.obligation.object=false) :
    m=.voluntary ∧ ∃ y,r.delivered=some y ∧ y.e.time.through t=true ∧
      Qualifies r.x.case.suit.obligation y.e ∧ y.e.what.units=r.x.case.suit.obligation.units := by
  obtain ⟨g,_,_,s,_⟩ := (observation ..).mp ok
  obtain ⟨y,k,u,_,rfl⟩ := (method_iff ..).mp s
  have j : (bench (view r t)).delivered=some y := (filtered ..).mpr ⟨k,u⟩
  obtain ⟨f,v⟩ := g.1.2.2.2.2.2.2 y j
  exact ⟨v.resolve_right (show tangible r.x.case.suit.obligation.object≠true by simp [h]),
    y,k,u,f.2.1,f.2.2.1⟩

theorem permitted (w r t) (h : Ready w r t) :
    Eligible w.policy r.x.case.suit r.x.case.date ∧
    accepts w.policy r.x.case.suit r.x.case.date .force=false ∧
    (0<r.award → Applies r.x.case ∧
      (Foreign.money r.x.case.suit.obligation.object=true → w.moneyFee=true)) := by
  have a := h.1.1.1.2.2.2.1
  refine ⟨⟨a.1,a.2.1,(alive_iff ..).mpr ⟨h.2.2.1,h.2.2.2.1⟩,a.2.2.2⟩,nonviolent ..,?_⟩
  intro n
  have nz : r.award≠0 := Nat.ne_of_gt n
  exact ⟨(h.1.1.2.resolve_left nz).2.1,fun g =>
    h.2.1.resolve_right (by simp [nz,g])⟩

end Dogma.Redress.Nature.Choice.Act.Cut
