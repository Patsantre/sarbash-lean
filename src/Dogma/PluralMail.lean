import Dogma.PluralCertainty
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.External
open Active




structure History where
  c : Case
  asOf : Moment
  letters : List Mail.Packet := []
  cash : List Wire := []
  clock : DemandTime.Clock := .receipt
  priority : Priority := .first
  effect : Effect := .fixed
  complete : Evidence
  deriving DecidableEq, Repr

def relevant (x : History) (p : Mail.Packet) :=
  let e := p.notice
  e.deal==(file x.c).deal && e.what.key==(file x.c).key &&
    about x.c e.what.toWhom e.what.byWhom && e.time.through x.asOf

def way (x : History) (p : Mail.Packet) :=
  (file x.c).route p.notice.what.toWhom p.notice.what.byWhom

def sound (x : History) (p : Mail.Packet) :=
  DemandTime.directed (way x p) p.notice &&
    (x.clock==.presentation || Mail.established x.asOf p)

def letters (x : History) := x.letters.filter (relevant x)
def messages (x : History) := (letters x).bind fun p =>
  (DemandTime.stamp x.clock p.notice).toList.map (Mail.dated p)

def wires (x : History) := (Trace.snapshot x.cash (file x.c).deal x.asOf).filter
  fun w => w.what.forKey==(file x.c).key

def rightSize (c : Case) (amount : Nat) :=
  !wholeThing (group c) || amount==(file c).face*c.scale

def authentic (c : Case) (w : Wire) :=
  about c w.what.giver w.what.recipient &&
    ((file c).route w.what.giver w.what.recipient).direct w && rightSize c w.what.units

def ids (x : History) :=
  (letters x).map (fun p => p.notice.uid) ++ (wires x).map Item.uid




def coherent (x : History) (p : Mail.Packet) :=
  sound x p || (DemandTime.directed (way x p) p.notice && p.notice.what.received.isNone &&
    (p.delivery==.unknown || p.delivery==.no))

def known (x : History) (d : Person) (t : Moment) :=
  (letters x).all fun p => p.notice.what.toWhom != d || sound x p ||
    t.earlier p.notice.time || (p.delivery==.no && p.notice.what.received.isNone && t.through p.untilDate)

theorem known_iff (x d t) : known x d t=true ↔
    ∀ p∈x.letters,relevant x p=true → p.notice.what.toWhom=d →
      sound x p=true ∨ t.earlier p.notice.time=true ∨
      (p.delivery=.no ∧ p.notice.what.received=none ∧ t.through p.untilDate=true) := by
  have implication (k j : Person) (b : Bool) :
      (k != j || b)=true ↔ (k=j → b=true) := by by_cases h : k=j <;> simp [h]
  simp only [known,letters,List.all_eq_true,List.mem_filter,and_imp,Bool.or_assoc,implication]
  have empty (r : Option Moment) : r.isNone=true ↔ r=none := by cases r <;> simp
  simp [or_assoc,and_assoc,empty]

def valid (x : History) :=
  x.complete==.yes && decide (0<x.c.scale) && (fromAll x.c || toAll x.c) &&
    (letters x).all (coherent x) && Many.distinct (ids x) &&
    Trace.ordered (wires x) && (wires x).all (authentic x.c)

theorem inScope (x p) : relevant x p=true ↔
    p.notice.deal=(file x.c).deal ∧ p.notice.what.key=(file x.c).key ∧
    p.notice.what.toWhom∈(file x.c).group.payers.ids ∧
    p.notice.what.byWhom∈(file x.c).group.holders.ids ∧ p.notice.time.through x.asOf=true := by
  simp [relevant,about,endpoints,and_assoc]

theorem genuine (x p) : sound x p=true ↔
    DemandTime.Directed (way x p) p.notice ∧ (x.clock=.presentation ∨
    ((∃ t,p.notice.what.received=some t) ∧ p.delivery=.yes) ∨
    (p.notice.what.received=none ∧ p.delivery=.no ∧ x.asOf.through p.untilDate=true)) := by
  cases h : p.notice.what.received <;>
    simp [sound,DemandTime.directed_iff,Mail.established,h,and_assoc]

theorem delivered (x e) : e∈messages x ↔ ∃ p∈x.letters,relevant x p=true ∧
    ∃ t,DemandTime.stamp x.clock p.notice=some t ∧ Mail.dated p t=e := by
  have aux (s : Option Moment) (t : Moment) : t∈s.toList ↔ s=some t := by
    cases s <;> simp [Option.toList] <;> exact eq_comm
  simp only [messages,letters,Joint.collect,List.mem_filter,List.mem_map,aux,and_assoc]

theorem inFile (x w) : w∈wires x ↔ w∈x.cash ∧ w.deal=(file x.c).deal ∧
    w.time.through x.asOf=true ∧ w.what.forKey=(file x.c).key := by
  simp [wires,Trace.snapshot,List.mem_filter,and_assoc]

def Valid (x : History) :=
  x.complete=.yes ∧ 0<x.c.scale ∧ (fromAll x.c=true ∨ toAll x.c=true) ∧
    (∀ p∈x.letters,relevant x p=true → coherent x p=true) ∧ Many.Distinct (ids x) ∧
    Trace.Admissible (wires x) ∧ ∀ w∈wires x,
      w.what.giver∈(file x.c).group.payers.ids ∧ w.what.recipient∈(file x.c).group.holders.ids ∧
      Qualifies ((file x.c).route w.what.giver w.what.recipient) w ∧
      (wholeThing (group x.c)=false ∨ w.what.units=(file x.c).face*x.c.scale)

theorem checked (x) : valid x=true ↔ Valid x := by
  simp [valid,Valid,List.all_eq_true,letters,List.mem_filter,Many.distinct_iff,Trace.ordered_iff,
    authentic,about,endpoints,rightSize,direct_iff,and_assoc]


def address (x : History) (d : Person) (t : Moment) :=
  target x.priority x.c.atDebt d t (messages x)

theorem freeBefore (x d t) : address x d t=.choice ↔ ∀ p∈x.letters,relevant x p=true →
    ∀ r, DemandTime.stamp x.clock p.notice=some r →
      live x.c.atDebt d t (Mail.dated p r)=false := by
  rw [address,voluntary]
  constructor
  · exact fun h p m g r u => h _ ((delivered ..).mpr ⟨p,m,g,r,u,rfl⟩)
  · intro h e he
    obtain ⟨p,m,g,r,u,rfl⟩ := (delivered ..).mp he
    exact h p m g r u

def separate (x : History) (w : Wire) := (messages x).all fun e =>
  e.what.debtor != w.what.giver || e.time != w.time || !(live x.c.atDebt w.what.giver (after w.time) e)

def earlierResult (x : History) (w : Wire) (ys : List Letter) :=
  effect x.effect w.what.recipient (target x.priority x.c.atDebt w.what.giver (after w.time) ys)

def agreed (x : History) (w : Wire) :=
  Order.agree w.time (messages x) (earlierResult x w)




def point (x : History) (d : Person) (t : Moment) : Window.Point :=
  ⟨x.c.atDebt,d,t,x.clock⟩

def unresolved (x : History) (w : Wire) :=
  Window.payment (point x w.what.giver w.time) x.priority (letters x) (messages x) w.what.recipient

theorem variants (x w b) : unresolved x w=some b ↔
    ∀ ys, Order.Prior w.time (messages x) ys →
    ∀ zs, Window.Allow (point x w.what.giver w.time) (letters x) zs →
      effect .fixed w.what.recipient
        (target x.priority x.c.atDebt w.what.giver (after w.time) (ys++zs))=some b :=
  Window.byAll ..

def allows (x : History) (w : Wire) :=
  if !toAll x.c || x.effect==.acceptance then some true
  else if known x w.what.giver w.time then
    if separate x w then effect x.effect w.what.recipient (address x w.what.giver w.time)
    else agreed x w
  else unresolved x w

def Counts (x : History) (w : Wire) :=
  toAll x.c=false ∨ x.effect=.acceptance ∨
    (known x w.what.giver w.time=true ∧
      ((separate x w=true ∧
        (address x w.what.giver w.time=.choice ∨
         address x w.what.giver w.time=.only w.what.recipient)) ∨
       (separate x w=false ∧ ∀ ys, Order.Prior w.time (messages x) ys →
         earlierResult x w ys=some true))) ∨
    (known x w.what.giver w.time=false ∧
      ∀ ys, Order.Prior w.time (messages x) ys →
      ∀ zs, Window.Allow (point x w.what.giver w.time) (letters x) zs →
        effect .fixed w.what.recipient
          (target x.priority x.c.atDebt w.what.giver (after w.time) (ys++zs))=some true)

theorem permitted (x w) : allows x w=some true ↔ Counts x w := by
  cases h : toAll x.c <;> cases m : x.effect <;> cases j : separate x w <;>
    cases u : known x w.what.giver w.time <;>
    simp [Counts,allows,h,m,j,u,variants,effect_iff,agreed,Order.unanimous]

theorem notOrdered (x w e) (a : toAll x.c=true) (b : e∈messages x)
    (d : e.what.debtor=w.what.giver) (m : e.time=w.time)
    (l : live x.c.atDebt w.what.giver (after w.time) e=true)
    (u : x.effect=.fixed) (ok : known x w.what.giver w.time=true) (v : Bool) :
    allows x w=some v ↔ ∀ ys, Order.Prior w.time (messages x) ys →
      earlierResult x w ys=some v := by
  have s : separate x w ≠ true := by
    intro h
    have q := List.all_eq_true.mp h e b
    simp [m,d,l] at q
  simp [allows,a,s,u,ok,agreed,Order.unanimous]

end Dogma.Plural.External
