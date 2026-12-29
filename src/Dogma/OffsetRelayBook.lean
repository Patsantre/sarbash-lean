import Dogma.OffsetRelayRule

set_option autoImplicit false
namespace Dogma.Offset.Relay



abbrev Amounts := Two Nat
abbrev Matrix := Two Amounts

def row (m : Matrix) (i : Slot) := (m.get i).one+(m.get i).two
def column (m : Matrix) (j : Slot) := m.one.get j+m.two.get j

def Two.put {α : Type} (v : Two α) (i : Slot) (x : α) : Two α :=
  match i with
  | .one => ⟨x,v.two⟩
  | .two => ⟨v.one,x⟩

def spend (m : Matrix) (i j : Slot) (n : Nat) :=
  m.put i ((m.get i).put j ((m.get i).get j+n))

theorem changed (m i j n k) :
    row (spend m i j n) k=row m k+(if k=i then n else 0) ∧
    column (spend m i j n) k=column m k+(if k=j then n else 0) := by
  cases i <;> cases j <;> cases k <;>
    simp [spend,Two.put,Two.get,row,column] <;> omega

def shares (z : Title) : Amounts := ⟨z.2.prior.b.units,z.2.acquired.b.units⟩
def fund (f : Facts) (j : Slot) := (f.sources.get j).claim.b.units
def room (z : Title) (m : Matrix) (i : Slot) := (shares z).get i-row m i
def balance (f : Facts) (m : Matrix) (j : Slot) := fund f j-column m j
def start : Matrix := ⟨⟨0,0⟩,⟨0,0⟩⟩

def Safe (f : Facts) (z : Title) (m : Matrix) :=
  ∀ k, row m k≤(shares z).get k ∧ column m k≤fund f k

def debit (w : Law) (f : Facts) (z : Title) (d : Dates) (m : Matrix) (a : Act) :=
  Joined.debit (allows w f d a) (room z m a.holder) (balance f m a.source) a.doc.n.what.amount

def Amount (w : Law) (f : Facts) (z : Title) (d : Dates) (m : Matrix) (a : Act) (n : Nat) :=
  Joined.Extent (Permitted w f d a) (room z m a.holder) (balance f m a.source)
    a.doc.n.what.amount n

theorem debit_iff (w f z d m a n) : debit w f z d m a=n ↔ Amount w f z d m a n :=
  Joined.extent _ _ _ _ _ _ (allows_iff ..)

theorem positive (w f z d m a) : 0<debit w f z d m a ↔
    Permitted w f d a ∧ 0<room z m a.holder ∧ 0<balance f m a.source := by
  have h := (debit_iff w f z d m a _).mp rfl
  rcases h with ⟨ok,b,c,_,k⟩|⟨no,v⟩
  · have p := ok.1.2.2.2.2.2.2
    simp only [ok,true_and]
    omega
  · simp [no,v]


def opportunity (w : Law) (f : Facts) (z : Title) (d : Dates) (m : Matrix)
    (i j : Slot) (t : Moment) :=
  readyAt w f d i j t && f.chain.second.move.date.through t &&
    decide (0<room z m i ∧ 0<balance f m j)

theorem opportunity_iff (w f z d m i j t) (refs : distinct f=true) :
    opportunity w f z d m i j t=true ↔ ∃ q, 0<debit w f z d m ⟨i,j,q,t⟩ := by
  simp only [opportunity,Bool.and_eq_true,decide_eq_true_eq,possible_iff _ _ _ _ _ _ refs,positive]
  exact ⟨fun ⟨⟨q,h⟩,k⟩ => ⟨q,h,k⟩,fun ⟨q,h,k⟩ => ⟨⟨q,h⟩,k⟩⟩

theorem safeStep {w f z d m a n} (h : Safe f z m) (ok : Amount w f z d m a n) :
    Safe f z (spend m a.holder a.source n) := by
  have lim : n≤room z m a.holder ∧ n≤balance f m a.source := by
    rcases ok with ⟨_,p,q,_⟩|⟨_,rfl⟩
    · exact ⟨p,q⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  unfold room balance at lim
  intro k
  rw [(changed ..).1,(changed ..).2]
  have bound := h k
  constructor
  · split
    · next e => rw [e] at bound ⊢; omega
    · omega
  · split
    · next e => rw [e] at bound ⊢; omega
    · omega

structure Book where
  amounts : List Nat
  used : Matrix
  deriving Repr, DecidableEq

def post (w : Law) (f : Facts) (z : Title) (d : Dates) (m : Matrix) : List Act → Book
  | [] => ⟨[],m⟩
  | a::xs =>
    let n := debit w f z d m a
    let b := post w f z d (spend m a.holder a.source n) xs
    ⟨n::b.amounts,b.used⟩

inductive Entries (w : Law) (f : Facts) (z : Title) (d : Dates) :
    Matrix → List Act → Book → Prop where
  | nil (m) : Entries w f z d m [] ⟨[],m⟩
  | cons {m a xs n b} : Amount w f z d m a n →
      Entries w f z d (spend m a.holder a.source n) xs b →
      Entries w f z d m (a::xs) ⟨n::b.amounts,b.used⟩

theorem records (w f z d m xs) : Entries w f z d m xs (post w f z d m xs) := by
  induction xs generalizing m with
  | nil => exact .nil _
  | cons a xs ih => exact .cons ((debit_iff ..).mp rfl) (ih _)

theorem entries_iff (w f z d m xs b) : post w f z d m xs=b ↔ Entries w f z d m xs b := by
  refine ⟨fun e => e ▸ records w f z d m xs,?_⟩
  intro h
  induction h with
  | nil => rfl
  | cons step _ ih => simp only [post,(debit_iff ..).mpr step,ih]

def total (m : Matrix) := row m .one + row m .two
def sum : List Nat → Nat
  | [] => 0
  | n::ns => n + sum ns

theorem invariant {w f z d m xs b} (ok : Entries w f z d m xs b) (base : Safe f z m) :
    Safe f z b.used ∧ total b.used=total m+sum b.amounts := by
  induction ok with
  | nil => exact ⟨base,rfl⟩
  | @cons m a _xs n b step _ ih =>
    obtain ⟨good,eq⟩ := ih (safeStep base step)
    refine ⟨good,?_⟩
    change total b.used=total m+sum (n::b.amounts)
    rw [eq,sum]
    unfold total
    rw [(changed ..).1,(changed ..).1]
    cases a.holder <;> simp <;> omega




def inside (f : Facts) (d : Dates) (a : Act) :=
  (named f a).toOption.isSome && d.one.through a.time && d.two.through a.time &&
  a.time.through f.chain.asOf && a.doc.n.time.through a.time &&
  (a.doc.n.what.received.isNone || a.doc.n.what.received==some a.time)

def InScope (f : Facts) (d : Dates) (a : Act) :=
  LocalKey.Identifies (index f a.holder a.source) a.doc ∧
  d.one.through a.time=true ∧ d.two.through a.time=true ∧ a.time.through f.chain.asOf=true ∧
  a.doc.n.time.through a.time=true ∧
  (a.doc.n.what.received=none ∨ a.doc.n.what.received=some a.time)

def linear : List Act → Bool
  | [] => true
  | a::xs => xs.all (fun b => a.time.earlier b.time) && linear xs

def Chronological : List Act → Prop
  | [] => True
  | a::xs => (∀ b∈xs,a.time.earlier b.time=true) ∧ Chronological xs

theorem linear_iff (xs) : linear xs=true ↔ Chronological xs := by
  induction xs with
  | nil => simp [linear,Chronological]
  | cons a xs ih => simp [linear,Chronological,List.all_eq_true,ih]

def ids (f : Facts) (xs : List Act) :=
  f.chain.first.move.id::f.chain.second.move.id::xs.map (fun a => a.doc.n.uid)

def check (f : Facts) (d : Dates) (xs : List Act) :=
  distinct f && Cut.ordered f.sources.one.proof && Cut.ordered f.sources.two.proof &&
  EventKeys.distinct (ids f xs) && linear xs && xs.all (inside f d)

def Coherent (f : Facts) (d : Dates) (xs : List Act) :=
  Unambiguous f ∧
  (∀ j, (f.sources.get j).basis.through (f.sources.get j).arisen=true ∧
    ∀ k, (f.sources.get j).claim.term=.on k → (f.sources.get j).arisen.through k=true) ∧
  EventKeys.Unique (ids f xs) ∧ Chronological xs ∧ ∀ a∈xs, InScope f d a

theorem check_iff (f d xs) : check f d xs=true ↔ Coherent f d xs := by
  have all (p : Slot → Prop) : (∀ i,p i) ↔ p .one ∧ p .two :=
    ⟨fun h => ⟨h _,h _⟩,fun h i => by cases i; exact h.1; exact h.2⟩
  have none (o : Option Moment) : o.isNone=true ↔ o=none := by cases o <;> simp
  simp only [check,Coherent,distinct_iff,all,Bool.and_eq_true,List.all_eq_true,inside,InScope,named_iff,
    Bool.or_eq_true,none,beq_iff_eq,EventKeys.distinct_iff,linear_iff,Cut.ordered_iff,
    Source.proof,Two.get,and_assoc]

structure Answer where
  rights : Title
  dates : Dates
  book : Book
  deriving Repr, DecidableEq

def evaluate (w : Law) (f : Facts) (xs : List Act) : Option Answer := do
  let z ← title f.chain
  let d ← receipts f
  guard (check f d xs)
  return ⟨z,d,post w f z d start xs⟩

def Result (w : Law) (f : Facts) (xs : List Act) (r : Answer) :=
  Trace f.chain r.rights ∧ Notified f r.dates ∧ Coherent f r.dates xs ∧
  Entries w f r.rights r.dates start xs r.book

theorem evaluate_iff (w f xs r) : evaluate w f xs=some r ↔ Result w f xs r := by
  cases r
  simp [evaluate,guard,Result,←title_iff,←receipts_iff,←entries_iff,←check_iff,and_assoc]
  exact ⟨fun ⟨_,h,_,u,k,rfl,rfl,r⟩ => ⟨h,u,k,r⟩,fun ⟨h,u,k,r⟩ => ⟨_,h,_,u,k,rfl,rfl,r⟩⟩

def remaining (r : Answer) :=
  r.rights.1.prior.b.units+room r.rights r.book.used .one+room r.rights r.book.used .two

theorem conservation {w f xs r} (ok : evaluate w f xs=some r) :
    remaining r + sum r.book.amounts=f.chain.debt.b.units ∧
    ∀ j, balance f r.book.used j + column r.book.used j=fund f j ∧
      room r.rights r.book.used j + row r.book.used j=(shares r.rights).get j := by
  obtain ⟨t,_,_,e⟩ := (evaluate_iff ..).mp ok
  obtain ⟨safe,eq⟩ := invariant e (by
    intro k; cases k <;> exact ⟨Nat.zero_le _,Nat.zero_le _⟩)
  have each (k) := And.intro (Nat.sub_add_cancel (safe k).2) (Nat.sub_add_cancel (safe k).1)
  refine ⟨?_,each⟩
  obtain ⟨_,_,_,_,_,_,_,amount,_⟩ := lineage t
  have a : room r.rights r.book.used .one+row r.book.used .one=r.rights.2.prior.b.units :=
    (each .one).2
  have b : room r.rights r.book.used .two+row r.book.used .two=r.rights.2.acquired.b.units :=
    (each .two).2
  have empty : total start=0 := rfl
  rw [empty,Nat.zero_add,total] at eq
  unfold remaining
  omega

theorem noDouble {w f xs r} (ok : evaluate w f xs=some r) (j : Slot) :
    r.book.used.one.get j+r.book.used.two.get j≤(f.sources.get j).claim.b.units ∧
    (r.book.used.one.get j=(f.sources.get j).claim.b.units → r.book.used.two.get j=0) ∧
    (r.book.used.two.get j=(f.sources.get j).claim.b.units → r.book.used.one.get j=0) := by
  have h := ((conservation ok).2 j).1
  unfold column fund at h
  omega

theorem oneBudget {w f xs r} (ok : evaluate w f xs=some r) (j k : Slot)
    (same : (f.sources.get j).claim.b.source=(f.sources.get k).claim.b.source) :
    r.book.used.one.get j+r.book.used.two.get k+balance f r.book.used j=fund f j := by
  have refs := (distinct_iff _).mpr ((evaluate_iff ..).mp ok).2.2.1.1
  cases (sameOrigin refs j k).mp same
  rw [Nat.add_comm]
  exact ((conservation ok).2 j).1



def charged (f : Facts) (id : Key) : List Act → List Nat → Nat
  | a::xs,n::ns =>
    (if (f.sources.get a.source).claim.b.source=id then n else 0) + charged f id xs ns
  | _,_ => 0

theorem bySource {w f z d m xs b} (refs : distinct f=true)
    (ok : Entries w f z d m xs b) (j : Slot) :
    b.amounts.length=xs.length ∧ column b.used j=column m j+
      charged f (f.sources.get j).claim.b.source xs b.amounts := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | @cons m a _ n b _ _ ih =>
    change (n::b.amounts).length=_ ∧ column b.used j=_
    simp only [List.length_cons,ih.1,ih.2,(changed ..).2,charged,sameOrigin refs]
    by_cases h : j=a.source
    · simp [h,Nat.add_assoc]
    · simp [h,Ne.symm h]

theorem sourceBalance {w f xs r} (ok : evaluate w f xs=some r) (j : Slot) :
    r.book.amounts.length=xs.length ∧
    charged f (f.sources.get j).claim.b.source xs r.book.amounts +
      balance f r.book.used j=(f.sources.get j).claim.b.units := by
  obtain ⟨_,_,h,es⟩ := (evaluate_iff ..).mp ok
  obtain ⟨len,spent⟩ := bySource ((distinct_iff _).mpr h.1) es j
  have zero : column start j=0 := by cases j <;> rfl
  rw [zero,Nat.zero_add] at spent
  rw [←spent,Nat.add_comm]
  exact ⟨len,((conservation ok).2 j).1⟩



theorem oneAct_iff (w f z d a) (tr : Trace f.chain z) (nt : Notified f d)
    (scope : Coherent f d [a]) :
    (∃ r n, evaluate w f [a]=some r ∧ r.book.amounts=[n] ∧ 0<n) ↔
    Presented f a ∧ Eligible w f d a.holder a.source a.time ∧
    0<(shares z).get a.holder ∧ 0<(f.sources.get a.source).claim.b.units := by
  have run : evaluate w f [a]=some ⟨z,d,post w f z d start [a]⟩ :=
    (evaluate_iff ..).mpr ⟨tr,nt,scope,records ..⟩
  have hr : row start a.holder=0 := by cases a.holder <;> rfl
  have hc : column start a.source=0 := by cases a.source <;> rfl
  have h : (∃ r n, evaluate w f [a]=some r ∧ r.book.amounts=[n] ∧ 0<n) ↔
      0<debit w f z d start a := by
    constructor
    · rintro ⟨r,n,hit,ns,hn⟩
      cases Option.some.inj (run.symm.trans hit)
      change [debit w f z d start a]=[n] at ns
      cases (List.cons.inj ns).1
      exact hn
    · exact fun pos => ⟨_,_,run,rfl,pos⟩
  rw [h,positive]
  simp only [Permitted,room,balance,fund,hr,hc,Nat.sub_zero,and_assoc]



theorem real (w f xs) : (∃ r, Result w f xs r) ↔
    ∃ z d, Trace f.chain z ∧ Notified f d ∧ Coherent f d xs := by
  exact ⟨fun ⟨r,a,b,c,_⟩ => ⟨r.rights,r.dates,a,b,c⟩,
    fun ⟨z,d,a,b,c⟩ => ⟨⟨z,d,post w f z d start xs⟩,a,b,c,records ..⟩⟩

theorem sameHistory {w v f xs r s} (a : Result w f xs r) (b : Result v f xs s) :
    r.rights=s.rights ∧ r.dates=s.dates := by
  exact ⟨Option.some.inj (((title_iff ..).mpr a.1).symm.trans ((title_iff ..).mpr b.1)),
    Option.some.inj (((receipts_iff ..).mpr a.2.1).symm.trans ((receipts_iff ..).mpr b.2.1))⟩

def words (p : Policy) : Law := ⟨.words,p,by decide⟩
def listed (p : Policy) : Law := ⟨.list,p,by decide⟩

structure Request where
  facts : Facts
  acts : List Act
  deriving Repr

structure Report where
  acquired : Option Title
  letters : Two Cut.State
  words322 : Option Answer
  list321 : Option Answer
  deriving Repr

def review (p : Policy) (q : Request) : Report :=
  ⟨title q.facts.chain,notices q.facts,evaluate (words p) q.facts q.acts,
    evaluate (listed p) q.facts q.acts⟩

theorem paired (p q r s) :
    ((review p q).words322=some r ∧ (review p q).list321=some s) ↔
    Result (words p) q.facts q.acts r ∧ Result (listed p) q.facts q.acts s := by
  simp only [review,evaluate_iff]



def underPlan (g : Joined.Plan) (p : Policy) (q : Request) : Option Answer :=
  match g.basis with
  | .could => none
  | .list => (review p q).list321
  | .words => (review p q).words322

theorem plan_iff (g p q r) :
    underPlan g p q=some r ↔
      ∃ w, w.text=g.basis ∧ w.policy=p ∧ Result w q.facts q.acts r := by
  obtain ⟨t,a,b⟩ := g
  constructor
  · intro h
    cases t
    · contradiction
    · exact ⟨listed p,rfl,rfl,(evaluate_iff ..).mp h⟩
    · exact ⟨words p,rfl,rfl,(evaluate_iff ..).mp h⟩
  · rintro ⟨⟨v,m,vok⟩,h,k,s⟩
    change v=t at h
    change m=p at k
    subst v m
    cases t
    · exact False.elim (vok rfl)
    · exact (evaluate_iff ..).mpr s
    · exact (evaluate_iff ..).mpr s



theorem joined_iff (st : Joined.Events) (g a p q r) :
    ((g,a)∈st.rows ∧ underPlan g p q=some r) ↔
    st.Admissible ∧ g.noBar ∈ st.other.noBar.options ∧ st.Result g a ∧
      ∃ w, w.text=g.basis ∧ w.policy=p ∧ Result w q.facts q.acts r := by
  rw [st.exact_rows,plan_iff,Evidence.option_iff]
  simp only [and_assoc]

theorem common (p q r) : (∃ g, underPlan g p q=some r) ↔
    (review p q).words322=some r ∨ (review p q).list321=some r := by
  constructor
  · rintro ⟨⟨t,a,b⟩,h⟩
    cases t
    · contradiction
    · exact .inr h
    · exact .inl h
  · rintro (h|h)
    · exact ⟨⟨.words,.free,true⟩,h⟩
    · exact ⟨⟨.list,.free,true⟩,h⟩

end Dogma.Offset.Relay
