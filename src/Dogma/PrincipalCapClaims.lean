import Dogma.PrincipalCapLedger
import Dogma.PromiseJointLimit

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap
open Tape (Writ)

structure Address where
  person : Person
  key : Key
  credited : Parts
  maximum : Nat
  deriving DecidableEq, Repr

structure Report where
  creditor : Person
  currency : Key
  second : Obligations.Surety.Component
  debtor : Address
  surety : Address
  window : Window
  deriving DecidableEq

def report (f : File) (r : Rules) (z : State) : Report :=
  let v := view f r z
  let address := fun s =>
    let b := title f.columns s
    Address.mk b.debtor b.key (credited f.columns z s) (v.amount s)
  ⟨f.cover.guaranty.creditor,f.packet.debt.currency,f.component,
    address .debtor,address .surety,v⟩



def calculate (f : File) (r : Rules) (t : Moment) (es : List Named) :=
  (evaluate f r t es).map (report f r)

def ask (f : File) (r : Rules) (t : Moment) (es : List Named) (s : Side) (x : Parts) :=
  (calculate f r t es).map fun a => a.window.ask s x

theorem calculate_iff (f r t es a) : calculate f r t es = some a ↔
    ∃ z, Allowed f r t es z ∧ report f r z = a := by
  simp only [calculate,← evaluate_iff]
  cases evaluate f r t es <;> simp

theorem titles {f} (q : Qualified f) :
    (title f.columns .debtor).key ≠ (title f.columns .surety).key ∧
    (title f.columns .debtor).debtor ≠ (title f.columns .surety).debtor ∧
    (title f.columns .debtor).creditor = (title f.columns .surety).creditor ∧
    (title f.columns .surety).basis = .accessory ∧
    ∀ s, (title f.columns s).object = .money f.packet.debt.currency ∧
      (title f.columns s).conduct = .doAct := by
  obtain ⟨⟨_,_,_,_,_,c,d,_,_,b,m⟩,k,l⟩ := q
  have a : Founded f.cover.guaranty ∧ f.packet.debt.principal = f.packet.debt.file.debt ∧
      f.packet.debt.file.debt.debtor = f.cover.guaranty.debtor ∧
      f.packet.debt.file.debt.creditor = f.cover.guaranty.creditor := by
    rcases m with e|e
    · obtain ⟨s,_,_,_,_,u,_,_,_,v,w,_⟩ := k e
      exact ⟨s,u,v,w⟩
    obtain ⟨s,_,_,_,_,u,_,_,_,v,w,_⟩ := l e
    exact ⟨s,u,v,w⟩
  obtain ⟨s,u,v,w⟩ := a
  refine ⟨Ne.symm d,?_,?_,rfl,?_⟩
  · simp only [title,File.columns,u,v]; exact s.1
  · simp only [title,File.columns,u,w]
  intro side
  cases side
  · simp only [title,File.columns,u]
    exact ⟨(b c).2.1,(b c).1⟩
  exact ⟨rfl,rfl⟩



def cash (s : Side) (xs : List Row) : Parts :=
  ⟨received s Parts.capital xs,received s Parts.interest xs⟩

def fromRows (f : File) (r : Rules) (xs : List Row) : Window :=
  let d := cash .debtor xs
  let p := cash .surety xs
  let u : Parts := ⟨f.due.capital - (d.capital + p.capital),
                    f.due.interest - (d.interest + p.interest)⟩
  ⟨u,portion (Scope.keep f u) p r.split,budget f - money .surety xs⟩

theorem cash_eq {f r t es z} (h : evaluate f r t es = some z) (s) :
    credited f.columns z s = cash s (lines (seen t es)) := by
  have a := (accounts h).1.ledger s
  have b := (accounts h).2.ledger s
  have e := (sound h).2.1 s
  simp only [Parts.total,credited,cash,extra,File.due,Parts.mk.injEq] at *
  omega

theorem window_eq {f r t es z} (h : evaluate f r t es = some z) :
    view f r z = fromRows f r (lines (seen t es)) := by
  have a := (accounts h).1.rest
  have b := (accounts h).2.rest
  dsimp only [view,fromRows]
  rw [byTitle h,cash_eq h]
  simp only [left,a,b,cash]



theorem query_iff (f r t es s x b) : ask f r t es s x = some b ↔
    (∃ z, Allowed f r t es z) ∧
      (Right (fromRows f r (lines (seen t es))) s x ↔ b = true) := by
  simp only [ask,calculate,← evaluate_iff]
  cases h : evaluate f r t es with
  | none => simp
  | some z =>
    simp only [Option.map_some,Option.some.injEq,report,←window_eq h,←ask_iff]
    have fact (u v : Bool) : (u = true ↔ v = true) ↔ u = v := by
      cases u <;> cases v <;> decide
    simp [fact]; rfl

theorem one {f r z} (c : Covered z) (s d x w) :
    step f r z (.ask s d x) = some w ↔ Right (view f r z) s x ∧ w = z := by
  have a : Right (view f r z) s x → Fits z x := by
    intro h
    cases s
    · exact h.2
    have p : under x (view f r z).exposed := h.2.1
    have q := bounds f r z
    exact ⟨Nat.le_trans p.1 q.1,Nat.le_trans p.2 q.2⟩
  rw [step_iff c,Permitted,←move_iff c,single c]
  exact and_congr_right fun k => and_iff_right (a k)

theorem pair {f r z} (c : Covered z) (d x p y w) :
    step f r z (.both d x p y) = some w ↔
    Right (view f r z) .debtor x ∧ Right (view f r z) .surety y ∧ w = z := by
  rw [step_iff c,Permitted,←move_iff c,together c]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2,h.2.2.2⟩
  rintro ⟨a,b,e⟩
  have u : under y (view f r z).exposed := b.2.1
  have v := bounds f r z
  exact ⟨⟨a,b⟩,a.2,⟨Nat.le_trans u.1 v.1,Nat.le_trans u.2 v.2⟩,e⟩



theorem bothWays (f r) {z} (c : Covered z) (d x p y w) :
    (step f r z (.both d x p y) = some w ↔
      ∃ u, step f r z (.ask .debtor d x) = some u ∧ step f r u (.ask .surety p y) = some w) ∧
    (step f r z (.both d x p y) = some w ↔
      ∃ u, step f r z (.ask .surety p y) = some u ∧ step f r u (.ask .debtor d x) = some w) := by
  simp only [pair c,one c]
  constructor
  · constructor
    · rintro ⟨a,b,e⟩; exact ⟨z,⟨a,rfl⟩,(one c ..).mpr ⟨b,e⟩⟩
    rintro ⟨_,⟨a,rfl⟩,b⟩; exact ⟨a,(one c ..).mp b⟩
  constructor
  · rintro ⟨a,b,e⟩; exact ⟨z,⟨b,rfl⟩,(one c ..).mpr ⟨a,e⟩⟩
  rintro ⟨_,⟨b,rfl⟩,a⟩
  exact ⟨((one c ..).mp a).1,b,((one c ..).mp a).2⟩

def May (f : File) (r : Rules) (z : State) (s : Side) (x : Parts) :=
  ∃ d, DemandOn (title f.columns s) d x ∧ step f r z (.ask s d x) = some z

def Both (f : File) (r : Rules) (z : State) (x y : Parts) :=
  ∃ d p, DemandOn (title f.columns .debtor) d x ∧ DemandOn (title f.columns .surety) p y ∧
    step f r z (.both d x p y) = some z

theorem may_iff {f r t es z} (h : evaluate f r t es = some z) (s x) :
    May f r z s x ↔ Right (fromRows f r (lines (seen t es))) s x := by
  rw [←window_eq h]
  have c := (sound h).1
  constructor
  · rintro ⟨d,_,a⟩; exact ((one c ..).mp a).1
  intro k
  have obj := ((titles ((evaluate_iff ..).mp h).1.valid).2.2.2.2 s).1
  exact ⟨writ f.columns s x,⟨rfl,rfl,rfl,obj,rfl,k.1⟩,(one c ..).mpr ⟨k,rfl⟩⟩

theorem jointChoice {f r t es z} (h : evaluate f r t es = some z) (x y) :
    Both f r z x y ↔ May f r z .debtor x ∧ May f r z .surety y := by
  have c := (sound h).1
  constructor
  · rintro ⟨d,p,a,b,e⟩
    obtain ⟨i,j,k⟩ := (pair c ..).mp e
    exact ⟨⟨d,a,(one c ..).mpr ⟨i,k⟩⟩,p,b,(one c ..).mpr ⟨j,k⟩⟩
  rintro ⟨⟨d,a,i⟩,p,b,j⟩
  exact ⟨d,p,a,b,(pair c ..).mpr ⟨((one c ..).mp i).1,((one c ..).mp j).1,rfl⟩⟩

theorem jointQuery {f r t es z} (h : evaluate f r t es = some z) (x y) :
    (report f r z).window.joint x y = true ↔ Both f r z x y := by
  rw [jointChoice h,may_iff h,may_iff h,←window_eq h]
  exact joint_iff ..




theorem debtorFirst {f r z w i m x} (c : Covered z)
    (pool : r.split = .pool) (a : Scope.main f = true) (b : Scope.more f = true)
    (h : step f r z (.pay .debtor i m x) = some w) :
    let v := view f r z
    let u := view f r w
    u.limitLeft = v.limitLeft ∧ u.unsecured = v.unsecured - x.total ∧
    u.secured = v.secured - (x.total - v.unsecured) := by
  obtain ⟨k,g⟩ := (step_iff c ..).mp h
  obtain ⟨d,e,j,l,_⟩ := posted k g
  simp at j l
  have rem : (view f r w).limitLeft = (view f r z).limitLeft := by
    simp only [view,credited,applied,j,l]
  have sum : (left w).total + x.total = (left z).total := by
    simp only [Parts.total]; omega
  have eq (s : State) : (view f r s).secured = min (view f r s).limitLeft (left s).total := by
    simp [Window.secured,view,portion,pool,Scope.keep,a,b,Parts.total]
  dsimp only [Window.unsecured]
  refine ⟨rem,?_⟩
  rw [eq,eq,rem]
  have due (s : State) : (view f r s).due = left s := rfl
  rw [due,due]
  omega




theorem suretyFirst {f r t es z w i m x} (h : evaluate f r t es = some z)
    (pool : r.split = .pool) (a : Scope.main f = true) (b : Scope.more f = true)
    (pay : step f r z (.pay .surety i m x) = some w) :
    let v := view f r z
    let u := view f r w
    u.limitLeft + x.total = v.limitLeft ∧ u.unsecured = v.unsecured ∧
    u.secured + x.total = v.secured := by
  obtain ⟨k,g⟩ := (step_iff (sound h).1 ..).mp pay
  obtain ⟨d,e,j,l,_⟩ := posted k g
  have enough : x.total ≤ (view f r z).limitLeft := k.2.1 rfl
  have cap := (sound h).2.2
  have noEx := (sound h).2.1 .surety
  obtain ⟨ca,cb⟩ := limits (initial f) ((evaluate_iff ..).mp h).2.path
  have u := ca.2.2.1
  have v := cb.2.2.1
  simp only [extra,excess,beginAt,startAt,Parts.total] at noEx u v
  simp only [if_true] at j l
  have paid : (credited f.columns w .surety).total =
      (credited f.columns z .surety).total + x.total := by
    simp only [credited,applied,Parts.total]
    omega
  have rem : (view f r w).limitLeft + x.total = (view f r z).limitLeft := by
    simp only [view,paid] at enough ⊢
    omega
  have sum : (left w).total + x.total = (left z).total := by
    simp only [Parts.total]; omega
  have eq (s : State) : (view f r s).secured = min (view f r s).limitLeft (left s).total := by
    simp [Window.secured,view,portion,pool,Scope.keep,a,b,Parts.total]
  dsimp only [Window.unsecured]
  rw [eq,eq]
  change _ ∧ (left w).total - _ = (left z).total - _ ∧ _
  omega

theorem sameWhenFunded {f r t es z} (h : evaluate f r t es = some z)
    (pool : r.split = .pool) (enough : Scope.fund f = true) (s x) :
    ask f r t es s x = Scope.ask f t es s x := by
  have old := (previous h).mpr enough
  have a := (accounts h).1.shared
  have b := (accounts h).2.shared
  have fuel : (Scope.keep f f.due).total ≤ budget f := by
    cases e : f.cover.guaranty.totalPaymentLimit with
    | some n =>
      simp [Scope.fund,e,Option.all] at enough
      simp [budget,e]; omega
    | none =>
      cases i : Scope.main f <;> cases j : Scope.more f <;>
        simp [budget,e,Scope.keep,i,j,Parts.total] <;> omega
  have p := (Scope.paidWithin old).1
  have bound : (Scope.keep f (left z)).total + (credited f.columns z .surety).total ≤ budget f := by
    cases i : Scope.main f <;> cases j : Scope.more f <;>
      simp [Scope.Supported,Scope.keep,i,j,Parts.total,left,credited,File.due] at p fuel ⊢ <;>
      simp only [File.due] at a b <;> omega
  have live := ((evaluate_iff ..).mp h).1.live
  simp only [ask,calculate,h,Scope.ask,old,Option.map_some,Option.bind_some,live,if_true,
    Option.some.injEq]
  change some ((view f r z).ask s x) = some (decide (0 < x.total ∧ x.capital ≤ (Scope.limit f z s).capital ∧ x.interest ≤ (Scope.limit f z s).interest))
  rw [Option.some.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [ask_iff,decide_eq_true_eq]
  cases s
  · rfl
  simp only [Right,report,view,portion,pool,Scope.limit,under,Parts.total] at bound ⊢
  omega

namespace Book
open Promise.Portfolio
open Promise.Portfolio.Articles (Bill)



def file (c : Credit) (b : Bill) (d : Moment) : File :=
  ⟨setup c,⟨Articles.pick c b .principal,d,c.cut,none,none⟩,
    .damages,Articles.left c b .damages,.no⟩

def vector (x : Parts) := [x.capital,0,0,x.interest,0]

theorem articles_iff {c n b d r} (pool : r.split = .pool)
    (ok : Articles.ready c n [b] = true) (opened : Articles.opened c b = true)
    (hi : b.gross.interest = 0) (hp : b.gross.clause = 0) (hc : b.gross.suitCosts = 0)
    (q : Qualified (file c b d)) (x : Parts) :
    let f := file c b d
    Articles.accept c n [b] (vector x) = true ↔
      (x.capital,x.interest) ∈ (view f r (beginAt f.columns)).maxima := by
  have good := (Articles.eligibleBook ..).mp ok
  have consistent := good.2.2 b (by simp)
  have lim : c.deed.totalPaymentLimit = some n := by
    have a := good.1
    simp only [admitted,Bool.and_eq_true,beq_iff_eq] at a
    exact a.1.1.1.1.1.1.1.1.2
  have check : c.deed.check = .ok () := by
    apply (founded _).mpr
    rcases q.1.2.2.2.2.2.2.2.2.2.2 with a|a
    · exact (q.2.1 a).1
    · exact (q.2.2 a).1
  have zeroI : Articles.left c b .interest = 0 := by simp [Articles.left,Volume.net,hi]
  have zeroP : Articles.left c b .penalty = 0 := by simp [Articles.left,Volume.net,hp]
  have zeroC : Articles.left c b .courtCosts = 0 := by simp [Articles.left,Volume.net,hc]
  dsimp only
  rw [maxima_iff]
  simp [Articles.accept,ok,Articles.fields,Articles.items,Articles.parts,
    Articles.shown c b _ consistent check,opened,zeroI,zeroP,zeroC,
    Promise.Portfolio.check,within,Promise.Portfolio.total,vector,free,under,view,Window.secured,portion,pool,
    Scope.keep,Scope.main,Scope.more,file,File.due,File.columns,Case.due,credited,applied,
    beginAt,startAt,JointPrincipal.left,budget,setup,lim,Articles.pick,Parts.total,and_assoc]

end Book


def Report.jointLimit (a : Report) := a.window.due.total



def Reports (f : File) (r : Rules) (t : Moment) (es : List Named) (a : Report) : Prop :=
  let xs := lines (seen t es)
  let v := fromRows f r xs
  (∃ z, Allowed f r t es z) ∧
  a = ⟨f.packet.debt.principal.creditor,f.packet.debt.currency,f.component,
    ⟨f.packet.debt.principal.debtor,f.packet.debt.principal.key,cash .debtor xs,v.due.total⟩,
    ⟨f.cover.guaranty.surety,f.cover.guaranty.id,cash .surety xs,min v.limitLeft v.exposed.total⟩,v⟩

theorem result_iff (f r t es a) : calculate f r t es = some a ↔ Reports f r t es a := by
  rw [calculate_iff]
  have equal {z} (h : Allowed f r t es z) :
      report f r z =
        let xs := lines (seen t es)
        let v := fromRows f r xs
        Report.mk f.packet.debt.principal.creditor f.packet.debt.currency f.component
          ⟨f.packet.debt.principal.debtor,f.packet.debt.principal.key,cash .debtor xs,v.due.total⟩
          ⟨f.cover.guaranty.surety,f.cover.guaranty.id,cash .surety xs,min v.limitLeft v.exposed.total⟩ v := by
    have e := (evaluate_iff ..).mpr h
    have same : f.packet.debt.principal.creditor = f.cover.guaranty.creditor :=
      (titles h.1.valid).2.2.1
    simp only [report,window_eq e,cash_eq e,same]
    rfl
  constructor
  · rintro ⟨z,h,rfl⟩; exact ⟨⟨z,h⟩,equal h⟩
  rintro ⟨⟨z,h⟩,e⟩
  exact ⟨z,h,(equal h).trans e.symm⟩

theorem attainable {f r t es a} (h : calculate f r t es = some a) :
    (∀ x y, a.window.collect x y = true →
       x.total + y.total ≤ a.jointLimit ∧ y.total ≤ a.surety.maximum) ∧
    (∃ x y, a.window.collect x y = true ∧ x.total + y.total = a.jointLimit ∧
      y.total = a.surety.maximum ∧ x.total = a.window.unsecured) ∧
    a.debtor.credited.total + a.surety.credited.total + a.jointLimit = f.due.total := by
  obtain ⟨z,k,rfl⟩ := (calculate_iff ..).mp h
  have e := (evaluate_iff ..).mpr k
  refine ⟨fun x y p => combined _ x y p,attain _ (bounds f r z),?_⟩
  have b := (ceiling e).1
  rw [←byTitle e,←byTitle e] at b
  exact b

end Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap
