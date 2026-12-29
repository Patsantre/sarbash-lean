import Dogma.RefundExamples
set_option autoImplicit false
namespace Dogma.Cession.Priority

def sameSource (x y : Move) := Warranty.rivals x y

theorem common (x y : Move) :
    sameSource x y = true ↔ x.id ≠ y.id ∧ x.deal=y.deal ∧ x.key=y.key ∧ x.old=y.old ∧
      x.debtor=y.debtor ∧ x.next ≠ y.next ∧ x.old ≠ x.next ∧ y.old ≠ y.next ∧
      x.old ≠ x.debtor ∧ x.next ≠ x.debtor ∧ y.next ≠ y.debtor := by
  simp [sameSource,Warranty.rivals,Bool.and_eq_true,and_assoc]



def aligned (x y : Move) :=
  x.id != y.id && x.deal==y.deal && x.key==y.key && x.old==y.old && x.debtor==y.debtor &&
    x.old != x.next && y.old != y.next && x.old != x.debtor &&
    x.next != x.debtor && y.next != y.debtor

theorem rival (x y) : sameSource x y=true ↔ aligned x y=true ∧ x.next≠y.next := by
  simp only [common,aligned,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨i,d,k,o,b,n,u,v,a,r,s⟩; exact ⟨i,d,k,o,b,u,v,a,r,s,n⟩
  · rintro ⟨i,d,k,o,b,u,v,a,r,s,n⟩; exact ⟨i,d,k,o,b,n,u,v,a,r,s⟩

def proper (x : Move) := x.old != x.next && x.next != x.debtor && x.old != x.debtor
def first (xs : List Move) :=
  if Many.distinct (xs.map Move.id) then
    xs.filter fun x => proper x && xs.all fun y => x==y || (aligned x y && x.date.earlier y.date)
  else []

theorem senior (xs : List Move) (x : Move) :
    x ∈ first xs ↔ Many.Distinct (xs.map Move.id) ∧ x ∈ xs ∧ proper x=true ∧
    ∀ y ∈ xs, x ≠ y → aligned x y=true ∧
      (x.date.day < y.date.day ∨ x.date.day=y.date.day ∧ x.date.pos < y.date.pos) := by
  rw [←Many.distinct_iff]
  cases h : Many.distinct (xs.map Move.id)
  · simp [first,h]
  simp [first,h,List.mem_filter,List.all_eq_true,Bool.and_eq_true,Moment.before_iff]
  intro _ _
  constructor
  · exact fun g y i ne => (g y i).resolve_left ne
  · intro g y i
    by_cases c : x=y
    · exact .inl c
    · exact .inr (g y i c)

theorem former (x y : Move) (different : x ≠ y) :
    Warranty.matched y (.prior x)=true ↔ x ∈ first [x,y] ∧ x.next≠y.next := by
  rw [senior]
  have q : Warranty.matched y (.prior x)=true ↔
      (aligned x y=true ∧ x.next≠y.next) ∧
        (x.date.day<y.date.day ∨ x.date.day=y.date.day ∧ x.date.pos<y.date.pos) := by
    rw [←rival,←Moment.before_iff]
    simp only [Warranty.matched,Bool.and_eq_true,sameSource]
  rw [q]
  constructor
  · rintro ⟨⟨ok,n⟩,date⟩
    have m := ok
    simp [aligned,and_assoc] at m
    obtain ⟨i,_,_,_,_,u,_,w,s,_⟩ := m
    refine ⟨⟨.cons (by simp [i]) (.cons (by simp) .nil),by simp,by simp [proper,u,w,s],?_⟩,n⟩
    intro a mem k
    simp at mem
    rcases mem with rfl|rfl
    · exact (k rfl).elim
    · exact ⟨ok,date⟩
  · rintro ⟨⟨_,_,_,f⟩,n⟩
    have p := f y (by simp) different
    exact ⟨⟨p.1,n⟩,p.2⟩

theorem later (xs : List Move) (x z : Move) (win : x ∈ first xs)
    (once : Many.Distinct ((xs++[z]).map Move.id))
    (same : aligned x z=true) (after : x.date.earlier z.date=true) :
    x ∈ first (xs++[z]) := by
  obtain ⟨_,i,h,u⟩ := (senior ..).mp win
  refine (senior ..).mpr ⟨once,(Joint.append ..).mpr (.inl i),h,?_⟩
  intro y j e
  rcases (Joint.append ..).mp j with k|k
  · exact u y k e
  · have q : y=z := by simpa using k
    subst y
    exact ⟨same,(Moment.before_iff ..).mp after⟩

theorem unique (xs : List Move) (x y : Move) (i : x ∈ first xs) (j : y ∈ first xs) : x=y := by
  obtain ⟨_,ax,_,hx⟩ := (senior xs x).mp i
  obtain ⟨_,ay,_,hy⟩ := (senior xs y).mp j
  by_cases e : x=y
  · exact e
  · have u := (hx y ay e).2
    have v := (hy x ax (Ne.symm e)).2
    omega

theorem tied (x y : Move) (i : x ≠ y) (t : x.date = y.date) :
    x ∉ first [x,y] ∧ y ∉ first [x,y] := by
  constructor
  · intro p
    have h := ((senior _ _).mp p).2.2.2 y (by simp) i
    rw [t] at h
    omega
  · intro p
    have h := ((senior _ _).mp p).2.2.2 x (by simp) (Ne.symm i)
    rw [t] at h
    omega

structure Paid where
  id : Key
  key : Key
  payer : Person
  toParty : Person
  onBehalfOfFirst : Bool
  units : Nat
  time : Moment
  forLater : Move
  deriving Repr, DecidableEq

def wrong (a b : Move) (p : Paid) :=
  sameSource a b && a.date.earlier b.date && b.date.through p.time &&
  p.forLater==b && p.key==a.key && p.payer==a.debtor && p.toParty==b.next && !p.onBehalfOfFirst && 0 < p.units

theorem trace (a b : Move) (p : Paid) :
    wrong a b p=true ↔ sameSource a b=true ∧ a.date.earlier b.date=true ∧ b.date.through p.time=true ∧
       p.forLater=b ∧ p.key=a.key ∧ p.payer=a.debtor ∧ p.toParty=b.next ∧ p.onBehalfOfFirst=false ∧ 0 < p.units := by
  simp [wrong,Bool.and_eq_true,and_assoc]

inductive Standard where | actual | should
  deriving DecidableEq, Repr
structure Notice where
  key : Key
  firstTransfer : Key
  about : Move
  party : Person
  kind : Standard
  fromTime : Moment
  proved : Moment
  deriving DecidableEq, Repr

def relates (a : Move) (k : Person) (seen : Moment) (x : Notice) :=
  x.about==a && x.key==a.key && x.firstTransfer==a.id && x.party==k && x.proved.through seen

def knows (a : Move) (k : Person) (whenPaid seen : Moment) (xs : List Notice) (complete : Bool) :
    Evidence :=
  let ys := xs.filter (relates a k seen)
  if !whenPaid.through seen || ys.any (fun x => x.fromTime.earlier a.date || x.proved.earlier x.fromTime)
    then .conflict
  else if ys.any (fun x => x.fromTime.through whenPaid) then .yes
  else if complete then .no else .unknown

theorem documentary (a : Move) (k : Person) (seen : Moment) (x : Notice) :
    relates a k seen x = true ↔ x.about=a ∧ x.key=a.key ∧ x.firstTransfer=a.id ∧ x.party=k ∧
      x.proved.through seen=true := by simp [relates,Bool.and_eq_true,and_assoc]

theorem known (a : Move) (k : Person) (t s : Moment) (xs : List Notice) (c : Bool) :
    knows a k t s xs c = .yes ↔
     t.through s=true ∧
     (∀ x ∈ xs, relates a k s x=true → x.fromTime.earlier a.date=false ∧ x.proved.earlier x.fromTime=false) ∧
     ∃ x ∈ xs, relates a k s x=true ∧ x.fromTime.through t=true := by
  have v : (xs.filter (relates a k s)).any
      (fun x => x.fromTime.earlier a.date || x.proved.earlier x.fromTime) = false ↔
      (∀ x ∈ xs, relates a k s x=true → x.fromTime.earlier a.date=false ∧ x.proved.earlier x.fromTime=false) := by
    rw [← Bool.not_eq_true,List.any_eq_true]
    simp [List.mem_filter]
  have w : (xs.filter (relates a k s)).any (fun x => x.fromTime.through t) = true ↔
      (∃ x ∈ xs, relates a k s x=true ∧ x.fromTime.through t=true) := by
    simp [List.any_eq_true,List.mem_filter,and_assoc]
  rw [← v,← w]
  simp only [knows]
  generalize xs.filter (relates a k s) = ys
  generalize ys.any (fun x => x.fromTime.earlier a.date || x.proved.earlier x.fromTime) = wrongDay
  generalize ys.any (fun x => x.fromTime.through t) = found
  cases t.through s <;> cases wrongDay <;> cases found <;> cases c <;> decide

inductive Voice where | author | alternative
  deriving DecidableEq, Repr

def covers (v : Voice) (left right : Evidence) (p : Bool × Bool) :=
  match v with
  | .author => left.allows p.1 && right.allows p.2
  | .alternative =>
    (left.allows p.1 && right.allows p.2 && !(p.1 && p.2)) ||
    (left.allows true && right.allows true && (p.1 != p.2))

def bearers (v : Voice) (l r : Evidence) :=
  [(false,false),(true,false),(false,true),(true,true)].filter (covers v l r)

theorem allocation (l r : Evidence) (x y : Bool) :
    (x,y) ∈ bearers .author l r ↔ x ∈ l.options ∧ y ∈ r.options := by
  cases x <;> cases y <;> simp [bearers,List.mem_filter,covers,Evidence.option_iff,Bool.and_eq_true]

theorem unionRule (l r : Evidence) (x y : Bool) :
    (x,y) ∈ bearers .alternative l r ↔
      (x ∈ l.options ∧ y ∈ r.options ∧ ¬(x=true ∧ y=true)) ∨
      (true ∈ l.options ∧ true ∈ r.options ∧ x ≠ y) := by
  cases x <;> cases y <;> simp [bearers,List.mem_filter,covers,Evidence.option_iff,Bool.and_eq_true]

def risk (v : Voice) (a b : Move) (p : Paid) (seen : Moment) (xs : List Notice) (complete : Bool) :=
  if wrong a b p then some (bearers v (knows a a.old p.time seen xs complete)
    (knows a b.next p.time seen xs complete))
  else none

theorem grounded (v a b p s xs c ys) (h : risk v a b p s xs c=some ys) :
    p.forLater=b ∧ p.forLater.deal=a.deal ∧ a.next≠b.next ∧
    (∀ x ∈ xs, relates a a.old s x=true → x.about=a) ∧
    (∀ x ∈ xs, relates a b.next s x=true → x.about=a) := by
  unfold risk at h
  split at h
  · rename_i ok
    obtain ⟨pair,_,_,link,_⟩ := (trace ..).mp ok
    exact ⟨link,link ▸ ((common ..).mp pair).2.1.symm,((rival ..).mp pair).2,
      fun _ _ r => ((documentary ..).mp r).1,fun _ _ r => ((documentary ..).mp r).1⟩
  cases h



def leading (xs : List Move) :=
  if Many.distinct (xs.map Move.id) then xs.filter fun x =>
    proper x && xs.all fun y => x==y || (aligned x y &&
      (x.date.earlier y.date || (x.date==y.date && x.next==y.next)))
  else []

def holders (xs : List Move) := (leading xs).map Move.next

theorem leading_iff (xs x) :
    x ∈ leading xs ↔ Many.Distinct (xs.map Move.id) ∧ x ∈ xs ∧ proper x=true ∧
      ∀ y ∈ xs, x ≠ y → aligned x y=true ∧
        (x.date.earlier y.date=true ∨ x.date=y.date ∧ x.next=y.next) := by
  rw [←Many.distinct_iff]
  cases h : Many.distinct (xs.map Move.id)
  · simp [leading,h]
  simp [leading,h,List.mem_filter,List.all_eq_true,Bool.and_eq_true]
  intro _ _
  constructor
  · exact fun g y i ne => (g y i).resolve_left ne
  intro g y i
  by_cases c : x=y
  · exact .inl c
  · exact .inr (g y i c)

theorem firstLeads (xs x) (h : x ∈ first xs) : x ∈ leading xs := by
  obtain ⟨a,b,c,d⟩ := (senior ..).mp h
  exact (leading_iff ..).mpr ⟨a,b,c,fun y i ne => ⟨(d y i ne).1,
    Or.inl ((Moment.before_iff ..).mpr (d y i ne).2)⟩⟩

theorem holderUnique (xs a b) (h : a ∈ holders xs) (k : b ∈ holders xs) : a=b := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp k
  obtain ⟨_,ix,_,tx⟩ := (leading_iff ..).mp hx
  obtain ⟨_,iy,_,ty⟩ := (leading_iff ..).mp hy
  by_cases eq : x=y
  · rw [eq]
  rcases (tx y iy eq).2 with e|e
  · rcases (ty x ix (Ne.symm eq)).2 with f|f
    · rw [Moment.before_iff] at e f; omega
    exact f.2.symm
  exact e.2

def winner (xs : List Move) := (first xs).head?
theorem wins (xs x) : winner xs=some x ↔ x ∈ first xs := by
  unfold winner
  cases k : first xs with
  | nil => simp
  | cons y ys =>
    have mem : y ∈ first xs := by rw [k]; exact .head _
    constructor
    · intro z
      have eq : y=x := Option.some.inj z
      rw [eq]
      exact List.mem_cons_self _ _
    intro z
    rw [← k] at z
    exact congrArg some (unique xs y x mem z)

def beforePayment (moves : List Move) (p : Paid) :=
  moves.filter (fun z => z.date.through p.time)

def eligible (moves : List Move) (p : Paid) (t : Moment) :=
  p.time.through t && decide (p.forLater ∈ beforePayment moves p) &&
    decide (p.id ∉ (beforePayment moves p).map Move.id)

def assessedRisk (v : Voice) (moves : List Move) (p : Paid) (seen : Moment)
    (ns : List Notice) (complete : Bool) :=
  if eligible moves p seen then
    (winner (beforePayment moves p)).bind fun a => risk v a p.forLater p seen ns complete
  else none

theorem registered (v moves p seen ns complete ys) :
    assessedRisk v moves p seen ns complete = some ys ↔
      p.time.through seen=true ∧ p.forLater ∈ beforePayment moves p ∧
      p.id ∉ (beforePayment moves p).map Move.id ∧ ∃ a ∈ first (beforePayment moves p),
        risk v a p.forLater p seen ns complete=some ys := by
  have e : eligible moves p seen=true ↔
      p.time.through seen=true ∧ p.forLater ∈ beforePayment moves p ∧
      p.id ∉ (beforePayment moves p).map Move.id := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  by_cases g : eligible moves p seen=true
  · simp only [assessedRisk,g,if_true,Option.bind_eq_some,wins]
    obtain ⟨h,k,l⟩ := e.mp g
    exact ⟨fun q => ⟨h,k,l,q⟩,fun q => q.2.2.2⟩
  simp only [assessedRisk,g,if_false]
  exact iff_of_false (by simp) (fun q => g (e.mpr ⟨q.1,q.2.1,q.2.2.1⟩))

theorem correctPayee (v moves p seen ns complete)
    (ok : p.toParty ∈ holders (beforePayment moves p)) :
    assessedRisk v moves p seen ns complete = none := by
  cases h : assessedRisk v moves p seen ns complete with
  | none => rfl
  | some ys =>
    obtain ⟨_,_,_,a,i,g⟩ := (registered ..).mp h
    have same := holderUnique _ _ _ (List.mem_map.mpr ⟨a,firstLeads _ _ i,rfl⟩) ok
    unfold risk at g
    split at g
    · rename_i wrongPayment
      obtain ⟨z,_,_,_,_,_,toParty,_⟩ := (trace ..).mp wrongPayment
      exact False.elim (((rival ..).mp z).2 (same.trans toParty))
    contradiction

end Dogma.Cession.Priority
