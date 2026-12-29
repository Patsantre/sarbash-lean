import Dogma.CessionSilent
import Dogma.CessionObjections

set_option autoImplicit false




namespace Dogma.Cession.TermsAt
open Mail

structure File where
  initial : Right
  payments : List (Item Delivery)
  box : Box
  move : Move
  give : Bool
  accept : Bool
  permitted : Bool
  asOf : Moment
  complete : Bool
  deriving Repr

def File.prefix (f : File) : List (Item Action) :=
  (f.payments.filter (fun p => p.time.through f.move.date)).map
    (fun p => ⟨p.uid,p.deal,p.time,.pay p.what⟩)

def File.offer (f : File) (s : State) : Basis :=
  .agreement ⟨f.move.old,f.move.next,f.give,f.accept,s.current.b.units⟩

def File.entry (f : File) (s : State) : Item Action :=
  ⟨f.move.id,f.move.deal,f.move.date,.pass f.move (f.offer s) f.permitted⟩

def File.journal (f : File) (s : State) := f.prefix ++ [f.entry s]


def ledger (f : File) : Option (State × State) :=
  (run f.box (beginAt f.initial) f.prefix).bind fun s =>
    if f.complete && f.move.date.through f.asOf && Trace.ordered (f.journal s)
    then (Mail.transfer s f.move (f.offer s) f.permitted).map (fun z => (s,z))
    else none

structure Ready (f : File) (s : State) : Prop where
  same : Matches s.current f.move
  positive : 0 < s.current.b.units
  ordinary : s.current.char = .ordinary
  gives : f.give = true
  accepts : f.accept = true
  permit : f.permitted = true


structure Facts (f : File) (s : State) extends Ready f s : Prop where
  complete : f.complete = true
  date : f.move.date.through f.asOf = true
  order : Trace.Admissible (f.journal s)
  prior : History f.box (beginAt f.initial) f.prefix s


def successor (s : State) (m : Move) : State :=
  {s with current := {s.current with b := replace s.current.b .creditor m.next},
          history := s.history ++ [m]}

theorem all_iff (f : File) (s z : State) :
    Mail.transfer s f.move (f.offer s) f.permitted = some z ↔
    Ready f s ∧ z = successor s f.move := by
  rw [step_iff]
  have n : count s.current (f.offer s) = s.current.b.units := Nat.min_self _
  have d : f.move.date.through f.move.date = true := by simp [Moment.through]
  constructor
  · rintro ⟨a,⟨_,_,m,p,o,⟨_,_,g,t⟩,_,v,_,acq,_⟩,_,rfl⟩
    refine ⟨⟨m,p,o,g,t,v⟩,?_⟩
    rw [acq,n]
    rfl
  · rintro ⟨h,rfl⟩
    refine ⟨splitAt s.current f.move s.current.b.units,
      ⟨⟨_,rfl,d,d⟩,d,h.same,h.positive,h.ordinary,⟨rfl,rfl,h.gives,h.accepts⟩,
       n.symm ▸ h.positive,h.permit,?_⟩,Nat.sub_self _,rfl⟩
    rw [n]
    exact (split_iff ..).mp rfl

theorem ledger_iff (f : File) (s z : State) :
    ledger f = some (s,z) ↔ Facts f s ∧ z = successor s f.move := by
  unfold ledger
  rw [Option.bind_eq_some]
  constructor
  · rintro ⟨u,h,e⟩
    split at e
    · rename_i ok
      simp only [Bool.and_eq_true,Trace.ordered_iff] at ok
      obtain ⟨w,k,j⟩ := Option.map_eq_some.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
      obtain ⟨m,rfl⟩ := (all_iff ..).mp k
      exact ⟨⟨m,ok.1.1,ok.1.2,ok.2,(run_iff ..).mp h⟩,rfl⟩
    · contradiction
  · rintro ⟨h,rfl⟩
    refine ⟨s,(run_iff ..).mpr h.prior,?_⟩
    rw [if_pos (by simp [h.complete,h.date,Trace.ordered_iff,h.order]),
        (all_iff ..).mpr ⟨h.toReady,rfl⟩]
    rfl

theorem possible (f : File) (s : State) :
    (∃ z, ledger f = some (s,z)) ↔ Facts f s := by
  simp [ledger_iff]

theorem prefix_iff (f : File) (x : Item Action) :
    x ∈ f.prefix ↔ ∃ p ∈ f.payments, p.time.through f.move.date = true ∧
      x = ⟨p.uid,p.deal,p.time,.pay p.what⟩ := by
  simp only [File.prefix,List.mem_map,List.mem_filter,and_assoc]
  apply exists_congr
  intro p
  rw [eq_comm (b := x)]

private theorem paidOnly (b : Box) (xs : List (Item Action)) (u s : State)
    (h : History b u xs s) (only : ∀ x ∈ xs, ∃ p, x.what = .pay p) :
    s.first = u.first ∧ s.history = u.history ∧
    s.current = {u.current with b := {u.current.b with units := s.current.b.units}} := by
  induction h with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | add u v s x xs ok _ ih =>
    obtain ⟨p,e⟩ := only x (List.mem_cons_self ..)
    obtain ⟨a,c,w⟩ := ih (fun y hy => only y (List.mem_cons_of_mem _ hy))
    simp only [Mail.next,e] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    exact ⟨a,c,w⟩

theorem origin {f : File} {s : State} (h : Facts f s) :
    s.first = f.initial.b.creditor ∧ s.history = [] ∧
    s.current = {f.initial with b := {f.initial.b with units := s.current.b.units}} := by
  apply paidOnly _ _ _ _ h.prior
  intro x hx
  obtain ⟨p,_,_,rfl⟩ := (prefix_iff ..).mp hx
  exact ⟨_,rfl⟩

theorem balanceAt {f : File} {s z : State} (h : ledger f = some (s,z)) :
    z.current.b.units = s.current.b.units ∧
    z.current.b.units + z.toHolder + z.toOthers = f.initial.b.units ∧
    z.toHolder + z.toOthers + z.ineffective = cash f.prefix ∧
    0 < z.current.b.units ∧ z.current.b.creditor = f.move.next ∧
    z.current.b.creditor ≠ s.current.b.creditor ∧
    z.current.b.debtor = f.initial.b.debtor ∧ z.current.terms = f.initial.terms ∧
    z.history = [f.move] ∧ z.first = f.move.old := by
  obtain ⟨g,rfl⟩ := (ledger_iff ..).mp h
  obtain ⟨a,d,w⟩ := origin g
  obtain ⟨_,_,_,seller,ne,_⟩ := g.same
  have amounts := Mail.balance _ _ _ _ g.prior
  simp only [assigned,paid,beginAt,Nat.add_zero,Nat.zero_add] at amounts
  refine ⟨rfl,amounts.1,amounts.2,g.positive,rfl,?_,?_,?_,?_,?_⟩
  · exact Ne.symm (seller ▸ ne : s.current.b.creditor ≠ f.move.next)
  · have v := congrArg (fun r : Right => r.b.debtor) w
    exact v
  · have v := congrArg Right.terms w
    exact v
  · change s.history ++ [f.move] = _
    rw [d]; rfl
  · exact a.trans ((congrArg (fun r : Right => r.b.creditor) w).symm.trans seller)

private theorem appendEntry (b : Box) (xs : List (Item Action)) (u s z : State)
    (h : History b u xs s) (x : Item Action) (k : Mail.next b s x = some z) :
    History b u (xs ++ [x]) z := by
  induction h with
  | empty => exact .add _ _ _ _ _ k (.empty _)
  | add _ _ _ _ _ step _ ih => exact .add _ _ _ _ _ step (ih k)

theorem allSeen {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, if_pos (h x (List.mem_cons_self ..)),
      ih (fun y a => h y (List.mem_cons_of_mem _ a))]


theorem replay {f : File} {s z : State} (h : ledger f = some (s,z))
    (t : Moment) (date : f.move.date.through t = true) :
    Mail.review f.initial f.box t (f.journal s) = some z := by
  obtain ⟨g,e⟩ := (ledger_iff ..).mp h
  have step : Mail.next f.box s (f.entry s) = some z := by
    have ok := (all_iff ..).mpr ⟨g.toReady,e⟩
    simpa [Mail.next,File.entry,g.same.1] using ok
  have cut : (f.journal s).filter (fun x => x.time.through t) = f.journal s := by
    apply allSeen
    intro x hx
    rcases Joint.append.mp hx with a|a
    · obtain ⟨p,_,d,rfl⟩ := (prefix_iff ..).mp a
      change p.time.through t = true
      simp only [Moment.through_iff] at d date ⊢
      omega
    · have q : x = f.entry s := by simpa using a
      subst x
      exact date
  rw [Mail.checked]
  dsimp only
  rw [cut]
  exact ⟨g.order,appendEntry _ _ _ _ _ g.prior _ step⟩


def File.reference (f : File) : Sole.Reference :=
  ⟨f.move.deal,f.move.old,f.move.next,f.give,f.accept,f.move.date,f.move.id,none⟩

open Bundle in
theorem silent_iff {f : File} {s z : State} (h : ledger f = some (s,z))
    (xs : List Satellite) (b : Right) (ys : List Satellite) :
    Silent.assign f.reference f.complete f.permitted [s.current] .together xs = some (b,ys) ↔
    s.current.b.basis = .agreement ∧
    (s.current.b.conduct = .doAct ∧ ∃ i, s.current.b.object = .money i) ∧
    linkedRight s.current (xs.filter (present f.move)) = s.current ∧
    Many.Distinct (s.current.b.key :: xs.map (·.term.key)) ∧
    linkedRight z.current (attached .together f.move xs) = b ∧
    attached .together f.move xs = ys := by
  obtain ⟨g,e⟩ := (ledger_iff ..).mp h
  obtain ⟨a,c,no,rfl⟩ := (step_iff ..).mp ((all_iff ..).mpr ⟨g.toReady,e⟩)
  obtain ⟨deal,key,debtor,_⟩ := g.same
  have list : Sole.listFor f.reference [s.current] = [s.current] := by
    simp [Sole.listFor,File.reference,deal]
  have event : Sole.transfer f.reference s.current =
      ⟨f.move,f.offer s,some f.move.date⟩ := by
    simp [Sole.transfer,File.reference,key,debtor,File.offer]
  rw [Silent.assign_iff]
  constructor
  · rintro ⟨r,one,_,src,money,_,links,y,ok,_,uniq,eq,items⟩
    have same := (List.cons.inj (list.symm.trans one)).1
    subst r
    rw [event] at ok links eq items
    have oneShare := Option.some.inj (((change_iff ..).mpr c).symm.trans
      ((change_iff ..).mpr ok))
    subst y
    exact ⟨src,money,links,uniq,eq,items⟩
  · rintro ⟨src,money,links,uniq,eq,items⟩
    refine ⟨_,list,rfl,src,money,g.complete,?_,a,?_,no,uniq,?_,?_⟩
    all_goals rw [event]
    · exact links
    · exact c
    · exact eq
    · exact items

end Dogma.Cession.TermsAt
