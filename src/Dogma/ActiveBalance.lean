import Dogma.ActiveArchive




set_option autoImplicit false
namespace Dogma.Plural.Active.Balance

inductive Answer where
  | closed
  | deferred (outstanding : Nat)
  | ready (outstanding : Nat) (letter : Bool) (destination : Address)
  deriving Repr, DecidableEq

def filed (a : FileAt) (r : Tape) (t : Moment) (p : Person) :=
  (scope a r t).demands.any (fun e => e.what.creditor == p)

theorem filed_iff (a r t p) : filed a r t p = true ↔
    ∃ e ∈ r.demands, e.what.creditor = p ∧
      e.what.key = a.debt.file.key ∧ e.deal = a.debt.file.deal ∧ debtor a = e.what.debtor ∧
      (∃ q, exactCeiling a.debt (debtor a) p = some q ∧ 0 < q.total) ∧
      a.due.through e.time = true ∧ e.time.through t = true ∧
      late a (debtor a) p e.time = false := by
  simp only [filed,scope,List.any_eq_true,List.mem_filter,beq_iff_eq,live_iff,by_now]
  constructor
  · rintro ⟨e,⟨m,h⟩,rfl⟩; exact ⟨e,m,rfl,h⟩
  · rintro ⟨e,m,rfl,h⟩; exact ⟨e,⟨m,h⟩,rfl⟩

def destination (a : FileAt) (v : Priority) (r : Tape) (t : Moment) :=
  target v a (debtor a) (after t) (scope a r t).demands

def response (a : FileAt) (v : Priority) (r : Tape) (t : Moment) (p : Person) (n : Nat) :=
  if n = 0 then Answer.closed
  else if a.due.through t && !late a (debtor a) p t then
    .ready n (filed a r t p) (destination a v r t)
  else .deferred n

def check (u : Effect) (v : Priority) (a : FileAt) (r : Tape) (t : Moment) (p : Person) :=
  if a.debt.file.group.holders.member p then
    (evaluate u v a r t).map (fun z => response a v r t p z.due)
  else none

theorem result (u v a r t p y) : check u v a r t p = some y ↔
    p ∈ a.debt.file.group.holders.ids ∧ ∃ z, Coherent a (scope a r t) ∧
      Moves u v a (scope a r t).demands (start a) (scope a r t).handovers z ∧
      response a v r t p z.due = y := by
  simp only [check,Parties.member_iff,Option.map_eq_some',evaluate_iff,and_assoc]
  split <;> simp_all [Option.map_eq_some',evaluate_iff,and_assoc]

theorem closed_iff (u v a r t p) : check u v a r t p = some .closed ↔
    p ∈ a.debt.file.group.holders.ids ∧ ∃ z, evaluate u v a r t = some z ∧ z.due = 0 := by
  have c (n : Nat) : response a v r t p n = .closed ↔ n=0 := by
    unfold response
    split
    · simp_all
    · split <;> simp_all
  simp only [result,c,evaluate_iff,and_assoc]

theorem ready_iff (u v a r t p n b k) : check u v a r t p = some (.ready n b k) ↔
    p ∈ a.debt.file.group.holders.ids ∧ ∃ z, evaluate u v a r t = some z ∧
      0 < z.due ∧ a.due.through t = true ∧ late a (debtor a) p t = false ∧
      z.due=n ∧ filed a r t p = b ∧ destination a v r t = k := by
  have c (m : Nat) : response a v r t p m = .ready n b k ↔
      0<m ∧ a.due.through t = true ∧ late a (debtor a) p t = false ∧
      m=n ∧ filed a r t p = b ∧ destination a v r t = k := by
    by_cases h : m=0
    · simp [response,h]
    have pos := Nat.pos_of_ne_zero h
    cases d : a.due.through t <;> cases e : late a (debtor a) p t <;> simp [response,h,d,e,pos]
  simp only [result,c,evaluate_iff,and_assoc]

theorem allReleased {u v a r t p} (h : check u v a r t p = some .closed) :
    ∀ q ∈ a.debt.file.group.holders.ids, check u v a r t q = some .closed := by
  intro q m
  exact (closed_iff ..).mpr ⟨m,((closed_iff ..).mp h).2⟩

theorem noMore {u v a r t p n b k} (h : check u v a r t p = some (.ready n b k)) :
    0<n ∧ n ≤ a.debt.file.face := by
  obtain ⟨_,z,j,g,_,_,rfl,_,_⟩ := (ready_iff ..).mp h
  have law := (conserved ((evaluate_iff ..).mp j).2).1
  simp only [start,sum,Nat.add_zero] at law
  exact ⟨g,law ▸ Nat.le_add_right _ _⟩

end Dogma.Plural.Active.Balance
