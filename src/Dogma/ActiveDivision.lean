import Dogma.ActiveSingle
import Dogma.SyndicateReceipt


set_option autoImplicit false
namespace Dogma.Plural.Active.Division
open ShareBack (others byPerson)
structure Sheet where
  scale : Nat
  rows : Table
  deriving Repr, DecidableEq

def ordinary (f : File) : Sheet :=
  ⟨f.group.holders.ids.length,equalTable f.group.holders.ids f.face⟩

def plan (f : File) (v : Method) (stakes : Table) (terms : Arrangement) : Option Sheet := do
  if !wellFormed f then none else
  let table ← directed f v stakes terms
  match table with
  | none => some (ordinary f)
  | some ys => if divided f .holders ys then some ⟨1,ys⟩ else none

def Planned (f : File) (v : Method) (stakes : Table) (terms : Arrangement) (z : Sheet) :=
  Frame f ∧
  ((source v stakes terms=some none ∧ z=ordinary f) ∨
    ∃ xs ys,source v stakes terms=some (some xs) ∧ Named.Same f.group.holders.ids xs ys ∧
      Plural.Division f .holders ys ∧ z=⟨1,ys⟩)

theorem plan_iff (f v stakes terms z) : plan f v stakes terms=some z ↔ Planned f v stakes terms z := by
  cases e : source v stakes terms with
  | none => simp [plan,directed,e,Planned]
  | some table =>
    cases table with
    | none =>
      cases t : wellFormed f <;> simp [plan,directed,e,Planned,←frame_iff,t] <;> exact eq_comm
    | some xs =>
      cases s : Named.arrange f.group.holders.ids xs with
      | none =>
        cases t : wellFormed f <;> simp [plan,directed,e,Planned,←frame_iff,t,←Named.arrange_iff,s]
      | some ys =>
        cases t : wellFormed f <;> cases k : divided f .holders ys <;>
          simp [plan,directed,e,Planned,←frame_iff,t,←Named.arrange_iff,s,←divided_iff,k] <;>
          exact eq_comm

theorem specification {f v stakes terms z} (h : Planned f v stakes terms z) :
    0<z.scale ∧ z.rows.map Prod.fst=f.group.holders.ids ∧ sum z.rows=f.face*z.scale ∧
    Many.Distinct (z.rows.map Prod.fst) := by
  obtain ⟨w,(⟨_,rfl⟩|⟨_,ys,_,_,g,rfl⟩)⟩ := h
  · have l := computed f.group.holders.ids f.face
    exact ⟨Nat.zero_lt_succ _,l.1,l.2,by simp [ordinary,l.1,w.2.1]⟩
  · have k : ys.map Prod.fst=f.group.holders.ids := g.2.1
    exact ⟨Nat.zero_lt_succ _,k,by simp [g.2.2],by simp [k,w.2.1]⟩

structure Receipt where
  a : FileAt
  p : Person
  tape : Tape
  t : Moment
  effect : Effect
  priority : Priority
  method : Method := .agreedOnly
  stakes : Table := []
  terms : Arrangement := .absent

def file (r : Receipt) := r.a.debt.file
def received (r : Receipt) :=
  let f := file r
  !wholeThing r.a.debt && Foreign.money f.object && f.group.holders.member r.p &&
    (evaluate r.effect r.priority r.a r.tape r.t).any (fun z =>
      z.due==0 && byPerson r.p z.credits==f.face)

def Entire (r : Receipt) :=
  wholeThing r.a.debt=false ∧ (∃ c,(file r).object=.money c) ∧
    r.p∈(file r).group.holders.ids ∧
    ∃ z,evaluate r.effect r.priority r.a r.tape r.t=some z ∧
      z.due=0 ∧ byPerson r.p z.credits=(file r).face

theorem entire (r) : received r=true ↔ Entire r := by
  cases g : evaluate r.effect r.priority r.a r.tape r.t <;>
    simp [received,g,Entire,Foreign.money_iff,Parties.member_iff,Option.any,and_assoc]

def ledger (r : Receipt) :=
  if received r then plan (file r) r.method r.stakes r.terms else none

theorem ledger_iff (r z) : ledger r=some z ↔
    Entire r ∧ Planned (file r) r.method r.stakes r.terms z := by
  simp only [ledger,←entire,←plan_iff]
  split <;> simp_all

theorem closed {r z} (h : ledger r=some z) :
    ∀ q∈(file r).group.holders.ids,
      Balance.check r.effect r.priority r.a r.tape r.t q=some .closed := by
  obtain ⟨_,_,_,_,e,j,_⟩ := ((ledger_iff ..).mp h).1
  exact fun _ m => (Balance.closed_iff ..).mpr ⟨m,_,e,j⟩
end Dogma.Plural.Active.Division
