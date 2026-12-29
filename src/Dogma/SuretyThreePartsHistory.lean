import Dogma.SuretyThreePartsBook



set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts
open Tape (Writ)

inductive Act where
  | ask (side : Side) (w : Writ) (x : Sum3)
  | both (d : Writ) (x : Sum3) (p : Writ) (y : Sum3)
  | pay (side : Side) (receipt : Key) (m : Delivery) (x : Sum3)
  deriving DecidableEq, Repr
abbrev Entry := Item Act



def Sum3.header (x : Sum3) : Parts := ⟨x.price+x.interest,x.damages⟩

def header (e : Entry) : Row :=
  ⟨e.uid,e.deal,e.time,match e.what with
    | .ask s w x => .ask s w x.header
    | .both d x p y => .both d x.header p y.header
    | .pay s i m x => .pay s i m x.header⟩

def Addressed (a : Input) (e : Entry) : Prop :=
  match e.what with
  | .ask s w x => DemandOn (bond a s) w x.header
  | .both d x p y => DemandOn (bond a .debtor) d x.header ∧ DemandOn (bond a .surety) p y.header
  | .pay s _ m x => Qualifies (bond a s) ⟨e.uid,e.deal,e.time,m⟩ ∧ m.units = x.amount

theorem header_iff (a : Input) (e : Entry) :
    checkRow a.old.columns (header e) = true ↔
      e.deal = a.bill.file.debt.deal ∧ a.credit.cut.earlier e.time = true ∧
      a.credit.deed.activeOn e.time.day = true ∧ Addressed a e := by
  have empty : Choice.unassigned a.old.packet e.uid = true := rfl
  simp only [checkRow,Bool.and_eq_true,beq_iff_eq,directed_iff,and_assoc]
  cases h : e.what <;> simp only [header,h,Directed,Addressed,File.columns,empty,true_and,←direct_iff,Bond.direct,bond]
  <;> rfl

def seen (t : Moment) (es : List Entry) := es.filter fun e => e.time.through t



def slips (es : List Entry) := es.filterMap fun e =>
  match e.what with
  | .pay _ i _ _ => some (Item.mk i e.deal e.time e)
  | _ => none

def fresh (a : Input) (k : Key) := a.credit.journal.all fun e => e.uid != k

def audit (a : Input) (t : Moment) (xs : List Entry) :=
  ready a && a.credit.cut.through t && a.credit.deed.activeOn t.day &&
    Trace.ordered xs && Trace.ordered (slips xs) &&
    xs.all (fun e => fresh a e.uid && checkRow a.old.columns (header e)) &&
    (slips xs).all (fun e => fresh a e.uid)

structure Admitted (a : Input) (t : Moment) (xs : List Entry) : Prop where
  facts : Facts a
  cut : a.credit.cut.through t = true
  live : a.credit.deed.activeOn t.day = true
  order : Trace.Admissible xs
  receipts : Trace.Admissible (slips xs)
  rows : ∀ e ∈ xs, (∀ r ∈ a.credit.journal, r.uid ≠ e.uid) ∧
    e.deal = a.bill.file.debt.deal ∧ a.credit.cut.earlier e.time = true ∧
    a.credit.deed.activeOn e.time.day = true ∧ Addressed a e
  distinct : ∀ e ∈ slips xs, ∀ r ∈ a.credit.journal, r.uid ≠ e.uid

theorem audit_iff (a t xs) : audit a t xs = true ↔ Admitted a t xs := by
  simp only [audit,Bool.and_eq_true,ready_iff,Trace.ordered_iff,List.all_eq_true,
    fresh,bne_iff_ne,header_iff,and_assoc]
  exact ⟨fun ⟨f,c,l,o,s,r,d⟩ => ⟨f,c,l,o,s,r,d⟩,fun ⟨f,c,l,o,s,r,d⟩ => ⟨f,c,l,o,s,r,d⟩⟩

def step (v : Window) : Act → Option Window
  | .ask s _ x => if v.ask s x then some v else none
  | .both _ x _ y => if v.joint x y then some v else none
  | .pay s _ _ x => if v.fits s x then some (v.post s x) else none

def play (v : Window) : List Entry → Option Window
  | [] => some v
  | e::es => (step v e.what).bind fun u => play u es



def Transition (v : Window) (act : Act) (u : Window) : Prop :=
  match act with
  | .ask s _ x => v.Right s x ∧ u = v
  | .both _ x _ y => v.Right .debtor x ∧ v.Right .surety y ∧ u = v
  | .pay s _ _ x =>
    u.due.add x = v.due ∧ u.exposed = v.exposed.sub x ∧
    u.free + (if s = .surety then x.amount else 0) = v.free ∧
    (s = .surety → x.Under v.exposed)

inductive Course : Window → List Entry → Window → Prop
  | empty (v) : Course v [] v
  | next {v u e es z} (act : Transition v (Item.what e) u) (tail : Course u es z) :
    Course v (e::es) z

theorem pay_iff (v s i m x u) : step v (.pay s i m x) = some u ↔
    v.fits s x = true ∧ u = v.post s x := by
  cases b : v.fits s x <;> simp [step,b,eq_comm]

theorem step_iff (v act u) : step v act = some u ↔ Transition v act u := by
  cases act with
  | ask s w x => cases b : v.ask s x <;> simp [step,Transition,←Window.ask_iff,b,eq_comm]
  | both d x p y =>
    simp only [step,Transition,←and_assoc,←Window.joint_iff]
    cases v.joint x y <;> simp [eq_comm]
  | pay s i m x =>
    rw [pay_iff,Window.fits_iff]
    cases s <;> cases v with
    | mk d e k =>
      cases d
      cases u with
      | mk f g l =>
        cases f
        cases g
        simp [Transition,Window.post,Sum3.Under,Sum3.add,Sum3.sub]
        omega

theorem play_iff (v es z) : play v es = some z ↔ Course v es z := by
  induction es generalizing v with
  | nil =>
    rw [play,Option.some.injEq]
    exact ⟨by rintro rfl; exact .empty _,fun h => by cases h; rfl⟩
  | cons e es ih =>
    rw [play,Option.bind_eq_some]
    simp only [step_iff,ih]
    exact ⟨fun ⟨_,k,q⟩ => .next k q,fun p => by cases p with | next k q => exact ⟨_,k,q⟩⟩

def evaluate (a : Input) (t : Moment) (es : List Entry) : Option Window :=
  let xs := seen t es
  if audit a t xs then play (opening a) xs else none

def Allowed (a : Input) (t : Moment) (es : List Entry) (v : Window) :=
  Admitted a t (seen t es) ∧ Course (opening a) (seen t es) v

theorem evaluate_iff (a t es v) : evaluate a t es = some v ↔ Allowed a t es v := by
  cases b : audit a t (seen t es) <;> simp [evaluate,Allowed,←audit_iff,b,play_iff]

def cash (s : Side) : List Entry → Sum3
  | [] => Sum3.zero
  | e::es => match e.what with
    | .pay j _ _ x => if s = j then x.add (cash s es) else cash s es
    | _ => cash s es



theorem accounts {v es u} (h : Course v es u) :
    ((cash .debtor es).add (cash .surety es)).add u.due = v.due ∧
    u.free + (cash .surety es).amount = v.free ∧
    u.exposed = v.exposed.sub ((cash .debtor es).add (cash .surety es)) := by
  induction h with
  | empty v => simp [cash,Sum3.zero,Sum3.add,Sum3.amount,Sum3.sub]
  | @next v w e _ u a _ ih =>
    cases k : e.what with
    | ask => simp [cash,Transition,k] at a ⊢; exact a.2 ▸ ih
    | both => simp [cash,Transition,k] at a ⊢; exact a.2.2 ▸ ih
    | pay s i m x =>
      simp only [Transition,k] at a
      obtain ⟨d,g,c,_⟩ := a
      obtain ⟨du,cu,gu⟩ := ih
      rw [←d,←c,gu,g]
      cases s <;> simp [cash,k,←du,Sum3.add,Sum3.amount,Sum3.sub,Sum3.mk.injEq] at cu ⊢ <;> omega

theorem stable {v es u} (h : Course v es u) (ok : v.Valid) (k : v.WholeLines) :
    u.Valid ∧ u.WholeLines := by
  induction h with
  | empty => exact ⟨ok,k⟩
  | @next v w e _ u a _ ih =>
    cases b : e.what with
    | ask => simp [Transition,b] at a; exact ih (a.2.symm ▸ ok) (a.2.symm ▸ k)
    | both => simp [Transition,b] at a; exact ih (a.2.2.symm ▸ ok) (a.2.2.symm ▸ k)
    | pay s i m x =>
      rw [b] at a
      have eq := ((pay_iff ..).mp ((step_iff ..).mpr a)).2
      rw [eq] at ih
      exact ih (Window.preserved ok s x) (Window.linesPost k s x)

structure Report where
  debtor : Bond
  surety : Bond
  paidD : Sum3
  paidP : Sum3
  now : Window
  deriving DecidableEq, Repr

def calculate (a : Input) (t : Moment) (es : List Entry) :=
  (evaluate a t es).map fun v =>
    Report.mk (bond a .debtor) (bond a .surety) (cash .debtor (seen t es)) (cash .surety (seen t es)) v

def query (a : Input) (t : Moment) (es : List Entry) (s : Side) (x : Sum3) :=
  (calculate a t es).map fun r => r.now.ask s x

theorem result_iff (a t es r) : calculate a t es = some r ↔
    Allowed a t es r.now ∧ r.debtor = bond a .debtor ∧ r.surety = bond a .surety ∧
    r.paidD = cash .debtor (seen t es) ∧ r.paidP = cash .surety (seen t es) := by
  cases r
  cases h : evaluate a t es <;> simp [calculate,←evaluate_iff,h,eq_comm,and_assoc,and_left_comm,and_comm]

theorem query_iff (a t es s x b) : query a t es s x = some b ↔
    ∃ v, Allowed a t es v ∧ (v.Right s x ↔ b = true) := by
  have lemmaBool (p q : Bool) : (p = true ↔ q = true) ↔ p = q := by
    cases p <;> cases q <;> decide
  cases h : evaluate a t es <;> simp [query,calculate,←evaluate_iff,h,←Window.ask_iff,lemmaBool]

theorem conserved {a t es r} (h : calculate a t es = some r) :
    (r.paidD.add r.paidP).add r.now.due = (opening a).due ∧
    r.paidD.amount + r.paidP.amount + r.now.due.amount = r.debtor.units ∧
    Promise.Portfolio.paid a.credit + r.paidP.amount + r.now.free = a.cap ∧
    r.paidP.amount + r.now.secured ≤ r.surety.units ∧
    r.now.Valid ∧ r.now.WholeLines := by
  obtain ⟨⟨ad,path⟩,d,p,i,j⟩ := (result_iff ..).mp h
  obtain ⟨u,k,v⟩ := accounts path
  rw [i,j,d,p]
  refine ⟨u,?_,?_,?_,stable path (validAt a) (linesAt a)⟩
  · change _ = (opening a).due.amount
    rw [←u]
    simp only [Sum3.amount,Sum3.add]
    omega
  · have q := ad.facts.terms.2
    change r.now.free + _ = a.cap - Promise.Portfolio.paid a.credit at k
    omega
  · change _ ≤ (opening a).secured
    have below : (cash .surety (seen t es)).Under (opening a).exposed := by
      clear v k u
      have aux {z xs w} (hist : Course z xs w) : (cash .surety xs).Under z.exposed := by
        induction hist with
        | empty => simp [cash,Sum3.zero,Sum3.Under]
        | @next z w e xs _ act _ ih =>
          cases g : e.what with
          | ask => simp [Transition,g] at act; simp [cash,g,←act.2,ih]
          | both => simp [Transition,g] at act; simp [cash,g,←act.2.2,ih]
          | pay s i m x =>
            simp only [Transition,g] at act
            rw [act.2.1] at ih
            cases s <;> simp [cash,g,Sum3.Under,Sum3.add,Sum3.sub] at act ih ⊢ <;> omega
      exact aux path
    rw [Window.secured,Window.secured,v]
    simp only [Sum3.amount,Sum3.Under,Sum3.sub,Sum3.add] at below k ⊢
    omega

theorem paidOn {a t es v e s i m x} (h : evaluate a t es = some v)
    (mem : e ∈ seen t es) (p : e.what = .pay s i m x) :
    m.forKey = (bond a s).key ∧ m.giver = (bond a s).debtor ∧
    m.recipient = a.bill.file.debt.creditor ∧ m.object = .money a.credit.currency ∧
    0 < m.units ∧ m.units = x.amount ∧
    (∀ f ∈ seen t es, ∀ j n y, f.what = .pay j i n y → e = f) := by
  have ad := ((evaluate_iff ..).mp h).1
  have g := (ad.rows e mem).2.2.2.2
  simp only [Addressed,p,Qualifies,Owes] at g
  obtain ⟨⟨_,k,⟨d,c,_,o,_⟩,pos⟩,sz⟩ := g
  have u := (own ad.facts).2.2.2.2.2 s
  refine ⟨k,d.symm,c.symm.trans u.2.1,o.symm.trans u.2.2.2.1,pos,sz,?_⟩
  intro f mf j n y py
  have slip {z : Entry} {w r q} (zmem : z ∈ seen t es) (p : z.what = .pay w i r q) :
      Item.mk i z.deal z.time z ∈ slips (seen t es) := by
    suffices ∀ xs : List Entry, z ∈ xs → Item.mk i z.deal z.time z ∈ slips xs from
      this _ zmem
    intro xs hz
    induction xs with
    | nil => cases hz
    | cons l xs ih =>
      rcases List.mem_cons.mp hz with rfl|tail
      · simp [slips,List.filterMap,p]
      have sm := ih tail
      cases b : l.what <;> simp [slips,List.filterMap,b] at sm ⊢ <;> simp [sm]
  exact congrArg Item.what (Trace.unique_id ad.receipts (slip mem p) (slip mf py) rfl)

theorem ownPayment {a t es v e i m x} (h : evaluate a t es = some v)
    (mem : e ∈ seen t es) (p : e.what = .pay .surety i m x) :
    m.forKey = a.credit.deed.id ∧ m.forKey ≠ a.bill.file.debt.key ∧
    (bond a .surety).direct ⟨e.uid,e.deal,e.time,m⟩ = true ∧
    (bond a .debtor).direct ⟨e.uid,e.deal,e.time,m⟩ = false := by
  have ad := ((evaluate_iff ..).mp h).1
  have g := (ad.rows e mem).2.2.2.2
  simp only [Addressed,p] at g
  have k := (paidOn h mem p).1
  have ne : m.forKey ≠ (bond a .debtor).key := by rw [k]; exact Ne.symm (own ad.facts).1
  refine ⟨k,ne,(direct_iff ..).mpr g.1,?_⟩
  exact Bool.eq_false_iff.mpr (fun b => ne ((direct_iff ..).mp b).2.1)


theorem byTitle {a t es v} (h : evaluate a t es = some v) (s) :
    money s ((seen t es).map header) = (cash s (seen t es)).amount := by
  have ok : ∀ e ∈ seen t es, Addressed a e :=
    fun e u => (((evaluate_iff ..).mp h).1.rows e u).2.2.2.2
  clear h
  generalize seen t es = xs at *
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have u := ok e (by simp)
    have k := ih (fun z hz => ok z (by simp [hz]))
    cases b : e.what with
    | ask | both => simp [money,cash,header,b,k]
    | pay j i m x =>
      simp only [Addressed,b] at u
      by_cases eq : s = j
      · subst j
        simp [money,cash,header,b,k,u.2,Sum3.add,Sum3.amount]
        omega
      simp [money,cash,header,b,k,eq]

theorem append (v es ys) :
    play v (es ++ ys) = (play v es).bind fun w => play w ys := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih => simp [play,ih,Option.bind_assoc]

theorem extend {a t es v} (h : evaluate a t es = some v) (ys u) :
    evaluate a t (es ++ ys) = some u ↔
    Admitted a t (seen t (es ++ ys)) ∧ play v (seen t ys) = some u := by
  have k := (play_iff ..).mpr ((evaluate_iff ..).mp h).2
  have eq : seen t (es ++ ys) = seen t es ++ seen t ys := by
    clear h k
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases b : e.time.through t <;> simp [seen,b] at ih ⊢ <;> exact ih
  rw [evaluate_iff,Allowed,←play_iff,eq,append,k]
  rfl

def May (a : Input) (v : Window) (s : Side) (x : Sum3) :=
  ∃ d, DemandOn (bond a s) d x.header ∧ step v (.ask s d x) = some v

def Both (a : Input) (v : Window) (x y : Sum3) :=
  ∃ d p, DemandOn (bond a .debtor) d x.header ∧ DemandOn (bond a .surety) p y.header ∧
    step v (.both d x p y) = some v

theorem may_iff {a} (h : Facts a) (v s x) : May a v s x ↔ v.Right s x := by
  constructor
  · rintro ⟨d,_,k⟩
    exact ((step_iff ..).mp k).1
  intro k
  have obj := ((PrincipalCap.titles h.valid).2.2.2.2 s).1
  exact ⟨writ a.old.columns s x.header,⟨rfl,rfl,rfl,obj,rfl,k.1⟩,(step_iff ..).mpr ⟨k,rfl⟩⟩

theorem jointChoice (a v x y) : Both a v x y ↔ May a v .debtor x ∧ May a v .surety y := by
  simp only [Both,May,step_iff,Transition,and_true]
  constructor
  · rintro ⟨d,p,i,j,l,m⟩
    exact ⟨⟨d,i,l⟩,p,j,m⟩
  rintro ⟨⟨d,i,l⟩,p,j,m⟩
  exact ⟨d,p,i,j,l,m⟩

theorem external_iff {a t es r} (h : calculate a t es = some r) (s x) :
    query a t es s x = some true ↔ May a r.now s x := by
  rw [query,h,may_iff ((result_iff ..).mp h).1.1.facts]
  change some (r.now.ask s x) = some true ↔ _
  rw [Option.some.injEq,Window.ask_iff]

theorem bothWays (v d x p y u) :
    (step v (.both d x p y) = some u ↔
      ∃ w, step v (.ask .debtor d x) = some w ∧ step w (.ask .surety p y) = some u) ∧
    (step v (.both d x p y) = some u ↔
      ∃ w, step v (.ask .surety p y) = some w ∧ step w (.ask .debtor d x) = some u) := by
  simp only [step_iff,Transition]
  constructor
  · constructor
    · rintro ⟨a,b,c⟩; exact ⟨v,⟨a,rfl⟩,b,c⟩
    rintro ⟨_,⟨a,rfl⟩,b,c⟩; exact ⟨a,b,c⟩
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨v,⟨b,rfl⟩,a,c⟩
  rintro ⟨_,⟨b,rfl⟩,a,c⟩; exact ⟨a,b,c⟩



theorem cashOrders {a t es v} (h : evaluate a t es = some v)
    {d p : Entry} {i m x j n y} (hd : d.what = .pay .debtor i m x)
    (hp : p.what = .pay .surety j n y) :
    ((∃ w, play v [d,p] = some w) ↔ v.collect x y = true) ∧
    ((∃ w, play v [p,d] = some w) ↔ v.collect x y = true) := by
  have lines := (stable ((evaluate_iff ..).mp h).2 (validAt a) (linesAt a)).2
  have two (u r : Entry) (s i m x j k n y)
      (g : u.what = .pay s i m x) (l : r.what = .pay j k n y) :
      (∃ w, play v [u,r] = some w) ↔
        v.fits s x = true ∧ (v.post s x).fits j y = true := by
    simp only [play,g,l,Option.bind_eq_some,pay_iff,Option.some.injEq]
    constructor
    · rintro ⟨_,_,⟨e,rfl⟩,_,⟨f,_⟩,_⟩; exact ⟨e,f⟩
    rintro ⟨e,f⟩
    exact ⟨_,_,⟨e,rfl⟩,_,⟨f,rfl⟩,rfl⟩
  rw [two _ _ _ _ _ _ _ _ _ _ hd hp,two _ _ _ _ _ _ _ _ _ _ hp hd]
  exact Window.orders lines x y



theorem amount_iff {a t es r} (h : calculate a t es = some r) (s n) :
    (∃ x, query a t es s x = some true ∧ x.amount = n) ↔
    0 < n ∧ n ≤ r.now.maximum s := by
  have ad := ((result_iff ..).mp h).1.1.facts
  have good := (conserved h).2.2.2.2.1
  have take (u : Sum3) (k : n ≤ u.amount) : ∃ x : Sum3, x.Under u ∧ x.amount = n := by
    let p := min n u.price
    let i := min (n-p) u.interest
    refine ⟨⟨p,i,n-p-i⟩,?_⟩
    simp only [p,i,Sum3.amount,Sum3.Under] at k ⊢
    omega
  simp only [external_iff h,may_iff ad]
  constructor
  · rintro ⟨x,⟨pos,d,g⟩,rfl⟩
    refine ⟨pos,?_⟩
    cases s <;> simp [Window.maximum,Window.secured,Sum3.Under,Sum3.amount] at d g ⊢ <;> omega
  rintro ⟨pos,k⟩
  cases s with
  | debtor =>
    obtain ⟨x,u,b⟩ := take r.now.due k
    exact ⟨x,⟨by omega,u,by simp⟩,b⟩
  | surety =>
    obtain ⟨cap,lim⟩ := Nat.le_min.mp k
    obtain ⟨x,u,b⟩ := take r.now.exposed lim
    have d : x.Under r.now.due := by
      simp only [Window.Valid,Sum3.Under] at good u ⊢
      omega
    exact ⟨x,⟨by omega,d,fun _ => ⟨u,by omega⟩⟩,b⟩



def frame (a : Input) (t : Moment) (r : Report) : Promise.Frame :=
  ⟨a.credit.deed,a.bill.file.debt,
   Promise.Portfolio.Articles.opened a.credit a.bill && a.credit.deed.activeOn t.day,
   some r.now.exposed.amount,a.credit.currency,Promise.Portfolio.paid a.credit + r.paidP.amount⟩

theorem promise_iff {a t es r} (h : calculate a t es = some r) (u) :
    Promise.demand .ordinary (frame a t r) = some u ↔
      0 < r.now.secured ∧ u = ⟨a.credit.deed.creditor,a.credit.deed.surety,a.credit.deed.id,
        a.bill.file.debt.key,.money a.credit.currency,r.now.secured⟩ := by
  have ad := ((result_iff ..).mp h).1.1
  have sel := ((Bool.and_eq_true ..).mp ad.facts.openAt).2
  have ok : Promise.eligible (frame a t r) = true := by
    simp [Promise.eligible,frame,ad.facts.checked,ad.facts.openAt,ad.live,sel]
  have rem : a.cap - (Promise.Portfolio.paid a.credit + r.paidP.amount) = r.now.free := by
    have k := (conserved h).2.2.1
    omega
  have eq : Promise.amount (frame a t r) r.now.exposed.amount = r.now.secured := by
    simp [Promise.amount,frame,ad.facts.terms.1,rem,Window.secured,Nat.min_comm]
  rw [Promise.action, and_iff_right ok]
  change (∃ n, some r.now.exposed.amount = some n ∧ _) ↔ _
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨n,rfl,k⟩
    rw [eq] at k
    exact k
  intro k
  refine ⟨_,rfl,?_⟩
  rw [eq]
  exact k



theorem cashHeader (xs : List Entry) (s) :
    PrincipalCap.cash s (xs.map header) = (cash s xs).header := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [PrincipalCap.cash,Sum3.header,Parts.mk.injEq] at ih
    cases h : e.what with
    | ask j _ x =>
      cases j <;> simp [PrincipalCap.cash,header,h,received,project,gross,cash,ih.1,ih.2,Sum3.header]
    | both =>
      simp [PrincipalCap.cash,header,h,received,project,gross,cash,ih.1,ih.2,Sum3.header]
    | pay j i m x =>
      by_cases eq : s = j
      · subst j
        simp [PrincipalCap.cash,header,h,received,project,gross,cash,ih.1,ih.2,Sum3.header,Sum3.add]
        omega
      simp [PrincipalCap.cash,header,h,received,project,gross,cash,ih.1,ih.2,Sum3.header,eq]




theorem oldHistory {a t es r ys z} (h : calculate a t es = some r)
    (old : PrincipalCap.evaluate a.old pool t ys = some z)
    (rows : lines (Caption.seen t ys) = (seen t es).map header)
    (d : r.paidD.interest = 0) (p : r.paidP.interest = 0) :
    PrincipalCap.view a.old pool z = r.now.project := by
  obtain ⟨⟨ad,path⟩,_,_,i,j⟩ := (result_iff ..).mp h
  have amount := byTitle ((evaluate_iff ..).mpr ⟨ad,path⟩) .surety
  obtain ⟨du,cap,ex⟩ := accounts path
  rw [←i,←j] at du ex
  rw [←j] at amount cap
  have rest : r.now.due = (opening a).due.sub (r.paidD.add r.paidP) := by
    rw [←du]
    simp [Sum3.add,Sum3.sub,Nat.add_sub_cancel_left]
  have fuel : r.now.free = (opening a).free - r.paidP.amount := by omega
  rw [PrincipalCap.window_eq old,rows,PrincipalCap.fromRows,
    cashHeader,cashHeader,←i,←j,amount,Window.project,rest,ex,fuel]
  have mask (b : Bool) (x y : Nat) :
      (if b then x else 0) - y = (if b then x-y else 0) := by cases b <;> simp
  simp [PrincipalCap.portion,pool,Scope.keep,Scope.main,Scope.more,Input.old,
    PrincipalCap.Book.file,PrincipalCap.budget,File.due,File.columns,Case.due,
    Promise.Portfolio.Articles.pick,Promise.Portfolio.setup,ad.facts.terms.1,opening,
    Sum3.header,Sum3.pair,Sum3.add,Sum3.sub,d,p,mask,Promise.Portfolio.free]

end Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts
