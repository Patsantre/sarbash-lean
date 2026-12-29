import Dogma.WritRequestsTitle




set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement.Writ.Requests
open Triangle Triangle.Opposition

def visible (xs : List Step) (c : Moment) := xs.filter (fun e => e.time.through c)

def fresh (s : File) (c : Moment) (e : Step) :=
  let p := dated s c
  let b := separate s.mode (Notice.seen s.notices c)
  e.deal==p.x.file.relation.debt.deal && p.actual.time.earlier e.time &&
  decide (e.uid∉keys s.mode p s.es s.notices) && (p.x.file.papers e.uid).isNone &&
  decide (e.time∉Notice.moments b) &&
  (events p s.es).all (fun r => r.time != e.time && r.what.received != some e.time)

def Fresh (s : File) (c : Moment) (e : Step) :=
  let p := dated s c
  let b := separate s.mode (Notice.seen s.notices c)
  e.deal=p.x.file.relation.debt.deal ∧ p.actual.time.earlier e.time=true ∧
  e.uid∉keys s.mode p s.es s.notices ∧ p.x.file.papers e.uid=none ∧
  e.time∉Notice.moments b ∧
  ∀ r∈events p s.es,r.time≠e.time ∧ r.what.received≠some e.time

def valid (s : File) (c : Moment) (xs : List Step) :=
  s.complete==.yes && belongs s.p s.objection && Trace.ordered xs && xs.all (fresh s c)

def Valid (s : File) (c : Moment) (xs : List Step) :=
  s.complete=.yes ∧ Earlier s.p s.objection ∧ Trace.Admissible xs ∧ ∀ e∈xs,Fresh s c e

theorem valid_iff (s c xs) : valid s c xs=true ↔ Valid s c xs := by
  have empty {α : Type} (z : Option α) : z.isNone=true ↔ z=none := by cases z <;> simp
  simp [valid,Valid,fresh,Fresh,related,Trace.ordered_iff,List.all_eq_true,empty,and_assoc]

structure State where
  basis : Title
  account : Account
  met : Bool
  deriving Repr, DecidableEq

def evaluate (s : File) (xs : List Step) (c : Moment) : Option State := do
  let ys := visible xs c
  if valid s c ys then
    let t ← root s c
    let b ← checkAt s c
    let z ← walk s t.amount t.amount ys
    some ⟨t,z,b⟩
  else none

theorem history (s xs c z) : evaluate s xs c=some z ↔
    Valid s c (visible xs c) ∧ Entitled s.share s.start s.clock (dated s c) s.es z.basis ∧
    Conditions s c z.met ∧ Journal s z.basis.amount z.basis.amount (visible xs c) z.account := by
  obtain ⟨t,z,b⟩ := z
  simp only [evaluate,gate,valid_iff,bind,Option.bind_eq_some,Option.some.injEq,
    State.mk.injEq,root,originates,checkAt,tested,accounted,Conditions]
  constructor
  · rintro ⟨v,_,r,_,d,_,j,rfl,rfl,rfl⟩
    exact ⟨v,r,d,j⟩
  · rintro ⟨v,r,d,j⟩
    exact ⟨v,_,r,_,d,_,j,rfl,rfl,rfl⟩

theorem balanceAt {s xs c z} (ok : evaluate s xs c=some z) :
    z.basis=title s.p z.basis.amount ∧ Earlier s.p s.objection ∧
    z.account.rows.map Row.event=visible xs c ∧
    (∃ n,Collected (visible xs c) n ∧ n+z.account.left=z.basis.amount) ∧
    z.basis.amount≤s.p.actual.what.units ∧ z.basis.amount≤s.p.x.demand.what.amount ∧
    z.basis.amount≤s.p.x.file.relation.bound ∧
    (z.met=false ↔ Omission s.mode s.horizon (dated s c) s.notices) := by
  obtain ⟨v,b,h,w⟩ := (history ..).mp ok
  obtain ⟨amt,rows⟩ := conserved w
  obtain ⟨id,_,cash,n,cap,_⟩ := bounds ((originates ..).mpr b)
  exact ⟨id,v.2.1,rows,⟨_,(Writ.received ..).mpr rfl,amt⟩,cash,n,cap,failed ((tested ..).mpr h)⟩

theorem line {s n k xs z} (ok : Journal s n k xs z) (r : Row) (mem : r∈z.rows) :
    r.before≤k ∧ Within s.p n r.before r.event ∧ Conditions s r.event.time r.met ∧
    cents r.event+r.after=r.before ∧ r.mayObject=answerFor s r.event r.met := by
  induction ok with
  | nil => cases mem
  | add leg seen amt _ ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      exact ⟨Nat.le_refl _,leg,seen,amt,rfl⟩
    · obtain ⟨le,rest⟩ := ih tail
      exact ⟨by omega,rest⟩



theorem request {s xs c z r t} (ok : evaluate s xs c=some z) (mem : r∈z.account.rows)
    (ask : r.event.what=.ask t) :
    t=title s.p t.amount ∧ 0<t.amount ∧ t.amount≤r.before ∧ r.before≤z.basis.amount ∧
    r.after=r.before ∧
    (r.mayObject=some .yes ↔
      Omission s.mode s.horizon (dated s r.event.time) s.notices ∧ s.objection.heldThen=.yes) := by
  obtain ⟨le,l,h,n,b⟩ := line ((history ..).mp ok).2.2.2 r mem
  simp only [Within,cents,answerFor,ask,Nat.zero_add] at l n b
  refine ⟨l.1,l.2.1,l.2.2.2,le,n,?_⟩
  rw [b,←failed ((tested ..).mpr h)]
  cases r.met <;> simp [power]

theorem refund {s xs c z r t d} (ok : evaluate s xs c=some z) (mem : r∈z.account.rows)
    (pay : r.event.what=.pay t d) :
    t=z.basis ∧ d.forKey=s.p.actual.uid ∧ d.giver=t.debtor ∧ d.recipient=t.creditor ∧
    d.object=s.p.x.file.relation.debt.object ∧ 0<d.units ∧ d.units+r.after=r.before ∧
    r.before≤t.amount ∧ r.mayObject=none := by
  obtain ⟨le,l,_,n,b⟩ := line ((history ..).mp ok).2.2.2 r mem
  simp only [Within,cents,answerFor,pay] at l n b
  obtain ⟨eq,g,u,i,obj,pos,_⟩ := l
  rw [eq]
  exact ⟨(balanceAt ok).1.symm,i,g,u,obj,pos,n,le,b⟩

theorem cutPrefix (xs : List Step) (c d : Moment) (le : c.through d=true)
    (ord : Trace.Admissible (visible xs d)) : ∃ ys,visible xs d=visible xs c++ys := by
  have advance (t : Moment) (h : t.through c=true) : t.through d=true := by
    simp only [Moment.through_iff] at le h ⊢
    omega
  unfold visible at *
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons e xs ih =>
    by_cases early : e.time.through c=true
    · simp only [List.filter_cons,early,advance _ early,if_true] at ord ⊢
      cases ord with
      | cons _ _ tail _ =>
        obtain ⟨ys,eq⟩ := ih tail
        exact ⟨ys,congrArg (List.cons e) eq⟩
    · by_cases later : e.time.through d=true
      · simp only [List.filter_cons,early,later,if_true,if_false] at ord ⊢
        cases ord with
        | cons _ _ _ sep =>
          have empty : xs.filter (fun a => a.time.through c)=[] := by
            apply List.filter_eq_nil.mpr
            intro a ha m
            have u := (sep a (List.mem_filter.mpr ⟨ha,advance _ m⟩)).2
            simp only [Moment.through_iff] at early m
            omega
          rw [empty]
          exact ⟨_,rfl⟩
      · simp [later,early] at ord ⊢
        exact ih ord

theorem retained {s xs c d u v} (le : Moment.through c d=true)
    (old : evaluate s xs c=some u) (new : evaluate s xs d=some v) :
    u.basis=v.basis ∧ ∃ ys more,visible xs d=visible xs c++ys ∧
      Journal s u.basis.amount u.account.left ys more ∧
      v.account.rows=u.account.rows++more.rows ∧ v.account.left=more.left ∧
      repaid ys+v.account.left=u.account.left := by
  obtain ⟨_,a,_,j⟩ := (history ..).mp old
  obtain ⟨f,b,_,k⟩ := (history ..).mp new
  have eq := fixed (s:=s) (c:=c) (d:=d) ((originates ..).mpr a) ((originates ..).mpr b)
  obtain ⟨ys,e⟩ := cutPrefix xs c d le f.2.2.1
  have w := (accounted ..).mpr k
  rw [←eq,e,continueAt,(accounted ..).mpr j] at w
  change (walk s u.basis.amount u.account.left ys).map (combine u.account)=some v.account at w
  obtain ⟨more,r,h⟩ := Option.map_eq_some'.mp w
  have tail := (accounted ..).mp r
  refine ⟨eq,ys,more,e,tail,?_⟩
  rw [←h]
  exact ⟨rfl,rfl,(conserved tail).1⟩




def asking (q : Bill) : Step := ⟨q.uid,q.deal,q.time,.ask q.what⟩

def reply (s : File) (xs : List Step) (q : Bill) :=
  (evaluate s (xs++[asking q]) q.time).map
    (fun z => (z.account.left,power z.met s.objection.heldThen))

theorem relevant (xs : List Step) (q : Bill) :
    visible (xs++[asking q]) q.time=visible xs q.time++[asking q] := by
  unfold visible
  induction xs with
  | nil => simp [asking,Moment.through]
  | cons e es ih => cases d : e.time.through q.time <;> simp [d,ih]

theorem noFuture (s : File) (xs extra : List Step) (c : Moment)
    (f : ∀ e∈extra,c.earlier e.time=true) :
    evaluate s (xs++extra) c=evaluate s xs c := by
  have view : visible (xs++extra) c=visible xs c := by
    unfold visible
    induction xs with
    | nil =>
      apply List.filter_eq_nil.mpr
      intro e he later
      have t := f e he
      simp only [Moment.before_iff,Moment.through_iff] at t later
      omega
    | cons e es ih => cases d : e.time.through c <;> simp [d,ih]
  simp only [evaluate,view]

theorem finalLine (s n xs q z b) (check : Conditions s q.time b) :
    Journal s n n (xs++[asking q]) z ↔
      ∃ first,Journal s n n xs first ∧ Within s.p n first.left (asking q) ∧
        z=⟨first.rows++[⟨asking q,first.left,first.left,b,some (power b s.objection.heldThen)⟩],
          first.left⟩ := by
  have atQ : checkAt s (asking q).time=some b := (tested ..).mpr check
  rw [←accounted,continueAt]
  simp only [bind,Option.bind_eq_some,Option.map_eq_some',accounted]
  have last (k : Nat) (out : Account) :
      Journal s n k [asking q] out ↔ Within s.p n k (asking q) ∧
      ⟨[⟨asking q,k,k,b,some (power b s.objection.heldThen)⟩],k⟩=out := by
    rw [←accounted,walk,gate,within]
    simp [atQ,walk,prepend,cents,answerFor,asking,checkAt] at *
    simp [atQ]
  simp only [last]
  constructor
  · rintro ⟨a,j,_,⟨w,rfl⟩,rfl⟩
    exact ⟨a,j,w,rfl⟩
  · rintro ⟨a,j,w,rfl⟩
    exact ⟨a,j,_,⟨w,rfl⟩,rfl⟩

def RequestFacts (s : File) (xs : List Step) (q : Bill) (k : Nat) :=
  Valid s q.time (visible xs q.time++[asking q]) ∧
  ∃ t,Entitled s.share s.start s.clock (dated s q.time) s.es t ∧
    (∃ first,Journal s t.amount t.amount (visible xs q.time) first ∧ first.left=k) ∧
    Within s.p t.amount k (asking q)

theorem decision (s xs q k e) : reply s xs q=some (k,e) ↔
    RequestFacts s xs q k ∧
    ∃ b,Conditions s q.time b ∧ e=power b s.objection.heldThen := by
  simp only [reply,Option.map_eq_some',history,relevant,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t,z,b⟩,⟨v,o,h,j⟩,rfl,rfl⟩
    dsimp only at o h j ⊢
    obtain ⟨first,f,w,rfl⟩ := (finalLine _ _ _ _ _ _ h).mp j
    exact ⟨⟨v,t,o,⟨first,f,rfl⟩,w⟩,b,h,rfl⟩
  · rintro ⟨⟨v,t,o,⟨first,f,rfl⟩,w⟩,b,h,rfl⟩
    exact ⟨⟨t,_,b⟩,⟨v,o,h,(finalLine _ _ _ _ _ _ h).mpr ⟨first,f,w,rfl⟩⟩,rfl,rfl⟩

theorem defence (s xs q k) : reply s xs q=some (k,.yes) ↔
    RequestFacts s xs q k ∧ (∃ b,Conditions s q.time b) ∧
    Omission s.mode s.horizon (dated s q.time) s.notices ∧ s.objection.heldThen=.yes := by
  rw [decision]
  constructor
  · rintro ⟨r,b,h,e⟩
    rw [←failed ((tested ..).mpr h)]
    cases b with
    | false => exact ⟨r,⟨_,h⟩,rfl,e.symm⟩
    | true => contradiction
  · rintro ⟨r,⟨b,h⟩,o,e⟩
    have miss := (failed ((tested ..).mpr h)).mpr o
    exact ⟨r,b,h,by rw [miss];exact e.symm⟩




structure Stable (s : File) (t : Moment) : Prop where
  paid : s.p.actual.time.through s.p.cut=true
  after : s.p.cut.earlier t=true
  acts : Notice.seen s.notices t=Notice.seen s.notices s.p.cut
  mail : events (dated s t) s.es=events s.p s.es

theorem passes {s t} (a : Stable s t) : s.p.actual.time.through t=true := by
  obtain ⟨m,n,_⟩ := a
  simp only [Moment.through_iff,Moment.before_iff] at *
  omega

theorem sameMail {s t} (a : Stable s t) :
    posted (dated s t) s.es=posted s.p s.es := by
  unfold posted
  rw [a.mail]
  simp only [Triangle.admissible,money,dated,Warning.supported,a.paid,passes a]
  rfl

theorem sameBasis {s t} (a : Stable s t) :
    root s t=origin s.share s.start s.clock s.p s.es := by
  unfold root origin
  rw [sameMail a]
  rfl

theorem throughNotice (v : Mode) (a : Notice.File) (c : Moment) :
    ∀ t∈Notice.moments (separate v (Notice.seen a c)),t.through c=true := by
  have marked {α : Type} (es : List (Item α)) :
      ∀ t∈(es.filter (fun e => e.time.through c)).map Item.time,t.through c=true := by
    intro t m
    obtain ⟨e,u,rfl⟩ := List.mem_map.mp m
    exact (List.mem_filter.mp u).2
  intro t m
  rw [Notice.moments,Joint.append,Joint.append] at m
  rcases m with ((m|m)|m)
  · cases v with
    | suit => cases m
    | ordinary =>
      cases j : a.suit with
      | none => simp [separate,Notice.seen,j,Option.filter] at m
      | some e =>
        cases d : e.time.through c <;> simp [separate,Notice.seen,j,Option.filter,d] at m
        rw [m]
        exact d
  · apply marked a.letters t
    cases v <;> exact m
  · apply marked a.joins t
    cases v <;> exact m

theorem throughAnswer (p : Payment) (es : List Answer) (e : Answer) (m : e∈events p es) :
    e.time.through p.cut=true ∧ ∀ u,e.what.received=some u → u.through p.cut=true := by
  obtain ⟨r,_,d,rfl⟩ := (Correspondence.received ..).mp m
  refine ⟨d,?_⟩
  cases w : r.what.received with
  | none => simp [known,Option.filter,w]
  | some u => cases n : u.through p.cut <;> simp [known,Option.filter,w,n]

theorem unchangedJoin (r : Warning.Process) (a : Notice.File) (c t : Moment)
    (le : c.earlier t=true) (suit : ∀ i u,r.suit=some (i,u) → u.through c=true) :
    Warning.joined r (next t) (Notice.seen a c).joins=
      Warning.joined r (next c) (Notice.seen a c).joins := by
  have both (u : Moment) (h : u.through c=true) :
      u.earlier (next c)=true ∧ u.earlier (next t)=true := by
    rw [show u.earlier (next c)=u.through c from Plural.Active.by_now u c,
        show u.earlier (next t)=u.through t from Plural.Active.by_now u t]
    simp only [Moment.through_iff,Moment.before_iff] at le h ⊢
    omega
  cases j : r.suit with
  | none => simp [Warning.joined,j]
  | some z =>
    obtain ⟨i,u⟩ := z
    obtain ⟨l,h⟩ := both u (suit i u j)
    simp only [Warning.joined,j,Option.all,l,h]
    have any (v : Moment) :
        (Notice.seen a c).joins.any (fun e => Warning.good r e i u (next v))=true ↔
        ∃ e∈(Notice.seen a c).joins, Warning.Proper r e i u (next v) := by
      simp [List.any_eq_true,Warning.good_iff]
    have eq : (Notice.seen a c).joins.any (fun e => Warning.good r e i u (next t))=
        (Notice.seen a c).joins.any (fun e => Warning.good r e i u (next c)) := by
      apply Bool.eq_iff_iff.mpr
      rw [any,any]
      constructor <;> rintro ⟨e,m,g⟩ <;>
        obtain ⟨x,y⟩ := both e.time (List.mem_filter.mp m).2 <;>
        refine ⟨e,m,?_⟩ <;> simp [Warning.Proper,x,y] at g ⊢ <;> exact g
    rw [eq]

theorem sameTest {s t} (a : Stable s t) :
    checkAt s t=attend s.mode s.horizon s.p s.es s.notices := by
  unfold checkAt attend
  dsimp only
  rw [sameMail a,show (dated s t).cut=t from rfl,a.acts]
  unfold noReuse
  rw [a.mail]
  cases g : posted s.p s.es with
  | false => simp
  | true =>
    have filed : ∀ i u,(dossier s.mode s.p.x (Notice.seen s.notices s.p.cut)).suit=some (i,u) →
        u.through s.p.cut=true := by
      intro i u h
      cases m : s.mode with
      | suit =>
        simp [m,dossier,process] at h
        have d := (parties _ _ g).1
        have l := a.paid
        rw [←h.2]
        simp only [Moment.through_iff,Moment.before_iff] at d l ⊢
        omega
      | ordinary =>
        simp only [m,dossier,Notice.relation,process] at h
        obtain ⟨e,w,eq⟩ := Option.map_eq_some'.mp h
        cases eq
        apply throughNotice .ordinary s.notices s.p.cut e.time
        simp [Notice.moments,separate,w]
    have j := unchangedJoin _ s.notices _ _ a.after filed
    simp only [next] at j
    simp only [dated,Warning.observed,a.paid,passes a,j]

    rfl

theorem singleFiled {s : File} {q : Bill} (a : Stable s q.time) (n : Nat) :
    Valid s q.time [asking q] ∧ Within s.p n n (asking q) ↔
    Filed s.mode s.p s.es s.notices [] q n s.complete ∧ Earlier s.p s.objection := by
  have never : ¬q.time.through s.p.cut=true := by
    have bound := a.after
    simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  have key : keys s.mode (dated s q.time) s.es s.notices=keys s.mode s.p s.es s.notices := by
    unfold keys
    rw [a.mail,show (dated s q.time).cut=q.time from rfl,a.acts]
    rfl
  have cash : s.p.actual.time.earlier q.time=true := by
    obtain ⟨p,e,_⟩ := a
    simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  have empty : q.time∉Notice.moments (separate s.mode (Notice.seen s.notices s.p.cut)) :=
    fun m => never (throughNotice _ _ _ _ m)
  have dates : ∀ r∈events s.p s.es,r.time≠q.time ∧ r.what.received≠some q.time := by
    intro r m
    obtain ⟨h,j⟩ := throughAnswer s.p s.es r m
    exact ⟨fun e => never (e ▸ h),fun e => never (j q.time e)⟩
  simp only [Valid,Fresh,Within,asking,Filed,←Trace.ordered_iff,key,a.mail,a.acts,Writ.received]
  simp [dated,Trace.ordered,cash,empty,repaid,a.after]
  rw [and_iff_left dates]
  simp only [and_assoc,and_comm,and_left_comm,and_self]

theorem firstRequest {s : File} {q : Bill} (a : Stable s q.time) (k : Nat) :
    RequestFacts s [] q k ↔
    ∃ t,origin s.share s.start s.clock s.p s.es=some t ∧
      Filed s.mode s.p s.es s.notices [] q t.amount s.complete ∧
      Earlier s.p s.objection ∧ k=t.amount := by
  have charge (t) : Entitled s.share s.start s.clock (dated s q.time) s.es t ↔
      origin s.share s.start s.clock s.p s.es=some t := by
    rw [←originates,←sameBasis a]
    rfl
  constructor
  · rintro ⟨v,t,o,⟨first,j,rfl⟩,w⟩
    change Journal _ _ _ [] _ at j
    cases j
    obtain ⟨f,b⟩ := (singleFiled a t.amount).mp ⟨v,w⟩
    exact ⟨t,(charge _).mp o,f,b,rfl⟩
  · rintro ⟨t,o,f,b,rfl⟩
    obtain ⟨v,w⟩ := (singleFiled a t.amount).mpr ⟨f,b⟩
    exact ⟨v,t,(charge _).mpr o,⟨_,.nil _,rfl⟩,w⟩

theorem agreement {s : File} {q : Bill} (a : Stable s q.time) (top : s.share=.maximum) :
    reply s [] q=oppose s.start s.clock s.mode s.horizon s.p s.es s.notices [] q
      s.complete s.objection := by
  have same (b) : Conditions s q.time b ↔ attend s.mode s.horizon s.p s.es s.notices=some b := by
    rw [←sameTest a]
    exact (tested ..).symm
  have eq (k e) : reply s [] q=some (k,e) ↔
      oppose s.start s.clock s.mode s.horizon s.p s.es s.notices [] q
        s.complete s.objection=some (k,e) := by
    rw [decision,firstRequest a,Writ.answer]
    simp only [top,maximum,same,repaid,Nat.sub_zero]
    constructor
    · rintro ⟨⟨t,o,f,d,k⟩,b,h,g⟩
      exact ⟨t,o,f,d,b,h,k,g⟩
    · rintro ⟨t,o,f,d,b,h,k,g⟩
      exact ⟨⟨t,o,f,d,k⟩,b,h,g⟩
  cases j : reply s [] q with
  | some u => exact ((eq u.1 u.2).mp j).symm
  | none =>
    cases d : oppose s.start s.clock s.mode s.horizon s.p s.es s.notices [] q
        s.complete s.objection with
    | none => rfl
    | some u => exact j.symm.trans ((eq u.1 u.2).mpr d)




theorem partialAgreement {s : File} {q : Bill} {r : Means.Instant.Result} {n : Nat}
    (a : Stable s q.time) (ordinary : s.mode=.ordinary)
    (old : Reviewed s.p.x r) (now : Admitted s.start s.clock s.p s.es r)
    (paid : Triangle.Proper s.p) (mail : posted s.p s.es=true)
    (route : Warning.defaultRoute s.p.x.file.relation.basis=.recourse)
    (share : Split s.share s.p r n) (pos : 0<n)
    (matchDocs : Notice.Attributed s.p.x (Notice.seen s.notices s.p.cut))
    (disjoint : noReuse .ordinary s.p s.es (Notice.seen s.notices s.p.cut)=true)
    (free : q.uid∉(events s.p s.es).map Item.uid) (k : Nat) (e : Evidence) :
    reply s [] q=some (k,e) ↔ k=n ∧
      PartCall.chosen s.horizon s.p s.notices ⟨q,s.complete⟩ s.objection n=
        some (title s.p n,e) := by
  let u := Notice.seen s.notices s.p.cut
  have sep : Notice.apart s.p u=true := (Bool.and_eq_true ..).mp disjoint |>.1
  have tick : q.time∉Notice.moments u := by
    intro h
    have t := throughNotice .ordinary s.notices s.p.cut q.time h
    have m := a.after
    simp only [Moment.before_iff,Moment.through_iff] at t m
    omega
  have good : origin s.share s.start s.clock s.p s.es=some (title s.p n) :=
    (originates ..).mpr ⟨mail,route,r,now,n,share,pos,rfl⟩
  have range : ∃ z,PartCall.range s.p=some z ∧ z.least≤n ∧ n≤z.most := by
    refine ⟨PartCall.allocation s.p r,(PartCall.returned ..).mpr ⟨paid,route,r,old,rfl⟩,?_⟩
    obtain ⟨r',h,allot,_⟩ := (bounds good).2.2.2.2.2
    have eq := Option.some.inj (((branch ..).mpr h).symm.trans ((branch ..).mpr now))
    subst r'
    exact (PartCall.interval _ _ _ _ _ (availableAmount _ _ _ _ _ now).2.1).mp allot
  have bill : Filed s.mode s.p s.es s.notices [] q n s.complete ↔
      InBounds s.p s.notices n ⟨q,s.complete⟩ := by
    simp only [Filed,InBounds,Writ.received,a.acts,ordinary,keys,separate]
    simp [repaid,←Trace.ordered_iff,Trace.ordered,matchDocs,show Notice.apart s.p
      (Notice.seen s.notices s.p.cut)=true from sep,show q.time∉Notice.moments
      (Notice.seen s.notices s.p.cut) from tick,Joint.append,free,and_assoc]
  have same (b : Bool) : Conditions s q.time b ↔
      Notice.Attendance.acts s.horizon s.p s.notices=some b := by
    change Tested _ _ _ _ _ _ ↔ _
    rw [←tested,show attend s.mode s.horizon (dated s q.time) s.es s.notices=checkAt s q.time
      from rfl,sameTest a,ordinary,Writ.observed,Notice.Attendance.afterPay]
    simp only [Seen,mail,disjoint,dossier,separate,paid,matchDocs,show Notice.apart s.p
      (Notice.seen s.notices s.p.cut)=true from sep]
    simp [and_assoc,and_left_comm,and_comm]
  rw [decision,firstRequest a,PartCall.atAmount,Opposition.withinRule]
  rw [and_iff_right range]
  have key : (title s.p n).amount=n := rfl
  simp [good,same,route,key,bill]
  simp only [eq_comm (a:=e),and_assoc,and_left_comm,and_comm]





def audit (s : File) (c : Moment) (k : Duty) : Option Finding :=
  if s.p.actual.time.through c then do
    let _ ← checkAt s c
    inspect s.mode s.horizon s.p.x s.notices (some s.p.actual.time) c k
  else inspect s.mode s.horizon s.p.x s.notices none c k

theorem audited (s c k y) : audit s c k=some y ↔
    (s.p.actual.time.through c=true ∧ (∃ b,Conditions s c b) ∧
      inspect s.mode s.horizon s.p.x s.notices (some s.p.actual.time) c k=some y) ∨
    (s.p.actual.time.through c=false ∧ inspect s.mode s.horizon s.p.x s.notices none c k=some y) := by
  cases d : s.p.actual.time.through c <;>
    simp [audit,d,bind,Option.bind_eq_some,Conditions,checkAt,tested,exists_and_right]

theorem onRecord {s c k y} (h : audit s c k=some y) :
    issue s.mode s.horizon s.p.x s.notices c k=some y.order := by
  rcases (audited ..).mp h with ⟨_,_,z⟩|⟨_,z⟩ <;> exact prescribed z

theorem missedAt {s c b} (ok : checkAt s c=some b) :
    b=false ↔ ∃ k y,audit s c k=some y ∧ y.applies=true ∧ y.state≠.timely := by
  have cash : s.p.actual.time.through c=true :=
    (parties _ _ ((tested ..).mp ok).1).2.1
  rw [failed ok]
  simp only [audit,cash,if_true,ok,bind,Option.bind]
  rfl

theorem earlierNotices (a : Notice.File) (u c : Moment) (le : u.through c=true) :
    Notice.seen (Notice.seen a c) u=Notice.seen a u := by
  have prior (t : Moment) (h : t.through u=true) : t.through c=true := by
    simp only [Moment.through_iff] at le h ⊢
    omega
  have ls (xs : List Warning.DeliveryRecord) :
      (xs.filter fun e => e.time.through c).filter (fun e => e.time.through u)=
      xs.filter (fun e => e.time.through u) := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      cases d : e.time.through u with
      | true => simp [d,prior _ d,ih]
      | false => cases g : e.time.through c <;> simp [d,g,ih]
  cases j : a.suit with
  | none => simp [Notice.seen,ls,j,Option.filter]
  | some e =>
    cases h : e.time.through u with
    | true => simp [Notice.seen,ls,j,Option.filter,h,prior _ h]
    | false => cases g : e.time.through c <;> simp [Notice.seen,ls,j,Option.filter,h,g]

theorem sameNotices (s : File) (xs : List Step) (c : Moment) (a : Notice.File)
    (same : Notice.seen a c=Notice.seen s.notices c) :
    evaluate {s with notices:=a} xs c=evaluate s xs c := by
  have test (u : Moment) (le : u.through c=true) : checkAt {s with notices:=a} u=checkAt s u := by
    have eq := (earlierNotices a u c le).symm.trans
      ((congrArg (fun b => Notice.seen b u) same).trans (earlierNotices s.notices u c le))
    simp only [checkAt,attend,dated,eq]
  have replay (n k : Nat) (ys : List Step) (ok : ∀ e∈ys,e.time.through c=true) :
      walk {s with notices:=a} n k ys=walk s n k ys := by
    induction ys generalizing k with
    | nil => rfl
    | cons e es ih =>
      simp only [walk,test e.time (ok _ (List.mem_cons_self ..)),
        ih _ (fun _ m => ok _ (List.mem_cons_of_mem _ m))]
      rfl
  have rule : valid {s with notices:=a} c (visible xs c)=valid s c (visible xs c) := by
    have dates : fresh {s with notices:=a} c=fresh s c := by
      funext e
      simp only [fresh,keys,dated,same]
    simp only [valid,dates]
  have now : c.through c=true := by simp [Moment.through]
  have keep (n : Nat) := replay n n (visible xs c) (fun _ m => (List.mem_filter.mp m).2)
  simp only [evaluate,rule,test _ now,keep]
  rfl




def Act (a : Notice.File) (c : Moment) (o : Order) (e : Warning.DeliveryRecord) :=
  e∈records a o.duty ∧ e.time.through c=true ∧ o.deal=e.deal ∧
  e.what.fromParty=o.actor ∧ e.what.toParty=o.main ∧ e.what.forId=o.document ∧
  o.since.earlier e.time=true

def Fulfilled (a : Notice.File) (c pay : Moment) (o : Order) :=
  ∃ e,Act a c o e ∧ (o.test=.paid → e.time.earlier pay=true)

theorem moment (h : Warning.Horizon) (pay c t : Moment) :
    t.earlier (stop h (some pay) c)=true ↔
    t.through c=true ∧ (h=.paid → t.earlier pay=true) := by
  simpa [horizon] using (cutoff h .join (some pay) c t)

theorem groundAt {s c k y} (ok : audit s c k=some y) :
    let a := Notice.seen s.notices c
    let r := dossier s.mode s.p.x a
    ∃ z,ground r k=some z ∧
      y=finding s.p.x r a s.horizon (some s.p.actual.time) c k z := by
  rcases (audited ..).mp ok with ⟨_,_,v⟩|⟨future,v⟩
  · obtain ⟨_,_,z,g,rfl⟩ := (inspection ..).mp v
    exact ⟨z,g,rfl⟩
  · obtain ⟨_,_,z,g,rfl⟩ := (inspection ..).mp v
    refine ⟨z,g,?_⟩
    cases k <;> cases s.horizon <;> simp [finding,horizon,stop,future]

theorem applicable {s c k y} (ok : audit s c k=some y) :
    y.order.duty=k ∧ y.order.test=horizon s.horizon k ∧
    (y.applies=true ↔ y.order.since.through c=true ∧
      (y.order.test=.paid → y.order.since.earlier s.p.actual.time=true)) := by
  obtain ⟨_,_,rfl⟩ := groundAt ok
  exact ⟨rfl,rfl,moment ..⟩

theorem given (v : Mode) (h : Warning.Horizon) (x : Claim) (a : Notice.File)
    (c : Moment) (k : Duty) (z : Key × Moment) (u : Moment) :
    Done (dossier v x (Notice.seen a c)) (Notice.seen a c) k z u ↔
      ∃ e,Act a c (make x h k z) e ∧ e.time.earlier u=true := by
  cases v <;> cases k <;>
    simp [Done,records,dossier,Notice.relation,process,Warning.Proper,Act,make,
      Notice.seen,List.mem_filter,and_assoc]

theorem performance {s c k y} (ok : audit s c k=some y) :
    (y.state=.timely ↔ Fulfilled s.notices c s.p.actual.time y.order) ∧
    (y.state=.late ↔ ¬Fulfilled s.notices c s.p.actual.time y.order ∧
        ∃ e,Act s.notices c y.order e) ∧
    (y.state=.absent ↔ ¬∃ e,Act s.notices c y.order e) := by
  obtain ⟨z,_,rfl⟩ := groundAt ok
  dsimp only [finding]
  have byCut := given s.mode s.horizon s.p.x s.notices c k z (next c)
  have past (e : Warning.DeliveryRecord) :
      e.time.earlier (next c)=e.time.through c := Plural.Active.by_now _ _
  let o := make s.p.x s.horizon k z
  have now : Done (dossier s.mode s.p.x (Notice.seen s.notices c)) (Notice.seen s.notices c)
      k z (next c) ↔ ∃ e,Act s.notices c o e := by
    rw [byCut]
    exact ⟨fun ⟨e,a,_⟩ => ⟨e,a⟩,fun ⟨e,a⟩ => ⟨e,a,(past e).trans a.2.1⟩⟩
  have bound : Done (dossier s.mode s.p.x (Notice.seen s.notices c)) (Notice.seen s.notices c)
      k z (stop (horizon s.horizon k) (some s.p.actual.time) c) ↔
      Fulfilled s.notices c s.p.actual.time o := by
    rw [given _ s.horizon]
    simp only [moment]
    exact ⟨fun ⟨e,a,_,b⟩ => ⟨e,a,b⟩,fun ⟨e,a,b⟩ => ⟨e,a,a.2.1,b⟩⟩
  rw [timely,late,absent,bound,now]
  exact ⟨Iff.rfl,Iff.rfl,⟨And.right,fun h => ⟨fun ⟨e,a,_⟩ => h ⟨e,a⟩,h⟩⟩⟩

theorem dateOfRequest {s xs q k} (h : RequestFacts s xs q k) :
    s.p.actual.time.earlier q.time=true := by
  exact (h.1.2.2.2 (asking q) (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).2.1

theorem right (s xs q k) : reply s xs q=some (k,.yes) ↔
    RequestFacts s xs q k ∧ s.objection.heldThen=.yes ∧
    ∃ j y,audit s q.time j=some y ∧ y.applies=true ∧ y.state≠.timely := by
  rw [defence]
  constructor
  · rintro ⟨f,⟨b,t⟩,miss,old⟩
    have ok : checkAt s q.time=some b := (tested ..).mpr t
    exact ⟨f,old,(missedAt ok).mp ((failed ok).mpr miss)⟩
  · rintro ⟨f,old,j,y,a,b,h⟩
    have u := dateOfRequest f
    have now : s.p.actual.time.through q.time=true := by simp [Moment.through,u]
    rcases (audited ..).mp a with ⟨_,⟨v,t⟩,_⟩|⟨later,_⟩
    · have ok : checkAt s q.time=some v := (tested ..).mpr t
      exact ⟨f,⟨v,t⟩,(failed ok).mp ((missedAt ok).mpr ⟨j,y,a,b,h⟩),old⟩
    · rw [now] at later
      contradiction




theorem afterPayment {s c k y} (ok : audit s c k=some y) (late : y.state=.late) :
    y.order.test=.paid ∧ ∃ e,Act s.notices c y.order e ∧
      s.p.actual.time.earlier e.time=true := by
  obtain ⟨no,e,a⟩ := (performance ok).2.1.mp late
  have test : y.order.test=.paid := by
    by_cases h : y.order.test=.paid
    · exact h
    · exact (no ⟨e,a,fun eq => (h eq).elim⟩).elim
  have time := a.2.1
  have bad : ¬e.time.earlier s.p.actual.time=true := fun m => no ⟨e,a,fun _ => m⟩
  refine ⟨test,e,a,?_⟩
  rcases (audited ..).mp ok with ⟨_,⟨b,t⟩,_⟩|⟨u,_⟩
  · have sep : Notice.apart (dated s c) (separate s.mode (Notice.seen s.notices c))=true :=
      ((Bool.and_eq_true ..).mp t.2.2.1).1
    have m : e.time∈Notice.moments (separate s.mode (Notice.seen s.notices c)) := by
      have entry : e∈records (Notice.seen s.notices c) y.order.duty := by
        have he := a.1
        cases h : y.order.duty <;> simp [records,h,Notice.seen,List.mem_filter,time] at he ⊢ <;> exact he
      rw [Notice.moments,Joint.append,Joint.append]
      cases d : y.order.duty with
      | warn =>
        rw [d] at entry
        left
        right
        cases s.mode <;> exact List.mem_map.mpr ⟨e,entry,rfl⟩
      | join =>
        rw [d] at entry
        right
        cases s.mode <;> exact List.mem_map.mpr ⟨e,entry,rfl⟩
    have neq : e.time≠s.p.actual.time := (((Notice.noReuse ..).mp sep).1 _ m).1
    exact ((Moment.total _ _).resolve_left bad).resolve_left neq
  · have g := Moment.through_iff s.p.actual.time c
    simp [u] at g
    simp only [Moment.through_iff,Moment.before_iff] at time bad
    omega

def pending (v : Mode) (h : Warning.Horizon) (x : Claim) (a : Notice.File) (c : Moment) :
    Option Notice.At := do
  let w ← inspect v h x a none c .warn
  let j := inspect v h x a none c .join
  pure ⟨w.state==.timely,j.isSome,j.all (fun y => !y.applies || y.state==.timely)⟩

theorem progressAgreement (v h x a c) : pending v h x a c=progress v x a c := by
  have exactState (r b k z t u) :
      (classify r b k z t u==.timely)=witness r b k z t := by
    cases g : witness r b k z t <;> cases p : witness r b k z (next u) <;>
      simp [classify,g,p]
  have notPaid : stop h none c=next c := by cases h <;> rfl
  cases g : (x.demand.time.through c && checked v x (Notice.seen a c)) with
  | false => simp only [pending,progress,inspect,g,Bool.false_eq_true,if_false];rfl
  | true =>
    simp only [pending,progress,inspect,g,if_true,ground,Option.map,bind,Option.bind,finding,
      horizon,notPaid,show stop .paid none c=next c from rfl,exactState]
    cases t : (dossier v x (Notice.seen a c)).suit with
    | none => simp [Warning.joined,t,Option.all];rfl
    | some z =>
      cases z
      simp [Warning.joined,t,Option.all,exactState,Warning.informed,witness,records,next]

end Dogma.Secondary.Correspondence.Settlement.Writ.Requests
