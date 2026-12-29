import FixChoiceInput




set_option autoImplicit false
namespace Revision.ProposalCheck
open Life Life.Ledger Mixed

def creditedRows : List Line → List Model.Recourse
  | [] => []
  | l :: ls => match l.flow with
    | .reimbursement j q _ _ => ⟨l.event.id,j,q⟩ :: creditedRows ls
    | _ => creditedRows ls

def payments (a : Answer) (j : EventId) (k : Pool) : List Model.Recourse :=
  let all := match k with
    | .credited => creditedRows a.principal.book.entries
    | .excess => a.receipts
  all.filter fun m => m.source == j && m.path.pool == k



structure View where
  id : EventId
  pool : Pool
  source : Option Event
  proposed : Option Path
  chosen : Option Path
  payments : List Model.Recourse
  paid : Money
  deriving Repr, DecidableEq

def view (a : Answer) (j : EventId) (k : Pool) : View :=
  let proposed := a.evidence.select j k
  let b := a.principal.book
  { id := j, pool := k, source := (b.lookup j).map Line.event
    proposed, payments := payments a j k
    chosen := match k with
      | .credited => proposed
      | .excess => a.choice j
    paid := match k with
      | .credited => b.reimbursed j .credited
      | .excess => (a.accounts j).paid }

inductive Problem where
  | duplicate
  | conflict
  | incompatible
  | noSource
  | ineligible (why : Gap)
  | condition (why : E.Status)
  | paymentMismatch (paid : Model.Recourse)
  deriving Repr, DecidableEq

def collisions (ps : List Path) (q : Path) : List Problem :=
  if ps = [q] then []
  else if ps.any (fun r => r != q) then
    if (ps.filter (· == q)).length > 1 then [.duplicate,.conflict] else [.conflict]
  else [.duplicate]

def grounds (a : Answer) (o : Offer) : List Problem :=
  let pool := if o.path.pool = o.pool then [] else [Problem.incompatible]
  pool ++ match a.principal.book.lookup o.source with
    | none => [.noSource]
    | some l =>
      if o.path.pool ≠ o.pool then []
      else
        let test := match candidate a.principal o.source o.path with
          | .error g => [Problem.ineligible g]
          | .ok _ => []
        let status := a.evidence.status l.event o.path
        test ++ if status = .supported then [] else [.condition status]

def differences (ms : List Model.Recourse) (q : Path) : List Problem :=
  (ms.filter fun m => m.path != q).map Problem.paymentMismatch

structure Row where
  offer : Offer
  groupPaths : List Path
  observed : View
  problems : List Problem
  deriving Repr, DecidableEq

def diagnose (a : Answer) (o : Offer) (ps : List Path) : Row :=
  let v := view a o.source o.pool
  ⟨o,ps,v,collisions ps o.path ++ grounds a o ++ differences v.payments o.path⟩

def row (xs : List Offer) (a : Answer) (o : Offer) : Row :=
  diagnose a o (paths xs o.source o.pool)


def rows (xs : List Offer) (a : Answer) := xs.map (row xs a)

theorem preserved (xs : List Offer) (a : Answer) :
    (rows xs a).map Row.offer = xs := by
  rw [rows, List.map_map]
  exact List.map_id ..

def passes (rs : List Row) : Bool := rs.all (fun r => decide (r.problems = []))


def Grounded (a : Answer) (o : Offer) : Prop :=
  o.path.pool = o.pool ∧ ∃ l c, a.principal.book.lookup o.source = some l ∧
    candidate a.principal o.source o.path = .ok c ∧
    a.evidence.status l.event o.path = .supported


def Agrees (a : Answer) (o : Offer) : Prop :=
  match o.pool with
  | .credited => ∀ q, E.Paid a.principal.book o.source q → q.pool = .credited → q = o.path
  | .excess => ∀ m ∈ a.receipts, m.source = o.source → m.path.pool = .excess → m.path = o.path

def Valid (xs : List Offer) (a : Answer) : Prop :=
  Unique xs ∧ ∀ o ∈ xs, Grounded a o ∧ Agrees a o

theorem collisions_iff (ps : List Path) (q : Path) :
    collisions ps q = [] ↔ ps = [q] := by
  unfold collisions
  split
  · simp_all
  next h =>
    split
    · split <;> simp [h]
    · simp [h]

theorem grounds_iff (a : Answer) (o : Offer) : grounds a o = [] ↔ Grounded a o := by
  by_cases k : o.path.pool = o.pool
  · cases look : a.principal.book.lookup o.source with
    | none => simp [Grounded,grounds,k,look]
    | some l =>
      cases c : candidate a.principal o.source o.path <;>
        by_cases s : a.evidence.status l.event o.path = .supported <;>
          simp [Grounded,grounds,k,look,c,s]
  · simp [Grounded,grounds,k]

theorem differences_iff (ms : List Model.Recourse) (q : Path) :
    differences ms q = [] ↔ ∀ m ∈ ms, m.path = q := by
  have nil (ds : List Model.Recourse) : ds.map Problem.paymentMismatch = [] ↔ ds = [] := by
    cases ds <;> simp
  rw [differences,nil,List.filter_eq_nil]
  simp

theorem credited_iff (ls : List Line) (m : Model.Recourse) :
    m ∈ creditedRows ls ↔ ∃ l ∈ ls, ∃ d s,
      l.flow = .reimbursement m.source m.path d s ∧ l.event.id = m.payment := by
  induction ls with
  | nil => simp [creditedRows]
  | cons l ls ih =>
    have eq (P : Line → Prop) : (∃ r ∈ l :: ls, P r) ↔ P l ∨ ∃ r ∈ ls, P r := by
      constructor
      · rintro ⟨r,mem,h⟩
        rcases List.mem_cons.mp mem with rfl|t
        · exact Or.inl h
        · exact Or.inr ⟨_,t,h⟩
      · rintro (h|⟨r,t,h⟩)
        · exact ⟨l,List.mem_cons_self ..,h⟩
        · exact ⟨r,List.mem_cons_of_mem _ t,h⟩
    rw [eq]
    cases f : l.flow <;> simp only [creditedRows,f,ih,List.mem_cons] <;> try simp
    cases m
    simp [eq_comm,and_assoc,and_comm,and_left_comm]

theorem agrees_iff (a : Answer) (o : Offer) :
    differences (payments a o.source o.pool) o.path = [] ↔ Agrees a o := by
  rw [differences_iff]
  cases o with
  | mk j k p =>
    cases k with
    | credited =>
      constructor
      · rintro h q ⟨l,mem,d,s,f⟩ k
        exact h ⟨l.event.id,j,q⟩ (List.mem_filter.mpr
          ⟨(credited_iff ..).mpr ⟨_,mem,d,s,f,rfl⟩,by simp [k]⟩)
      · intro h m mem
        obtain ⟨t,w⟩ := List.mem_filter.mp mem
        obtain ⟨l,u,d,s,f,_⟩ := (credited_iff ..).mp t
        simp only [Bool.and_eq_true,beq_iff_eq] at w
        rw [w.1] at f
        exact h _ ⟨_,u,d,s,f⟩ w.2
    | excess =>
      simp [Agrees,payments,List.mem_filter,and_imp]

theorem row_iff (xs : List Offer) (a : Answer) (o : Offer) :
    (row xs a o).problems = [] ↔
      select xs o.source o.pool = some o.path ∧ Grounded a o ∧ Agrees a o := by
  simp only [row,diagnose,view,List.append_eq_nil,collisions_iff,grounds_iff,
    agrees_iff,selected,and_assoc]

theorem passes_iff (xs : List Offer) (a : Answer) :
    passes (rows xs a) = true ↔ Valid xs a := by
  simp only [passes,rows,List.all_eq_true,decide_eq_true_eq,List.mem_map,Valid,unique_iff]
  constructor
  · intro h
    have t := fun o m => (row_iff xs a o).mp (h _ ⟨o,m,rfl⟩)
    exact ⟨fun o m => (t o m).1,fun o m => (t o m).2⟩
  · rintro ⟨u,g⟩ _ ⟨o,m,rfl⟩
    exact (row_iff ..).mpr ⟨u o m,g o m⟩

end Revision.ProposalCheck
