import Dogma.ReplyWrit



set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement.Writ
open Triangle Triangle.Opposition

inductive Action where
  | ask (t : Title)
  | pay (t : Title) (d : Delivery)
  deriving Repr, DecidableEq
abbrev Step := Item Action
abbrev Bill := Item Title

def receipt (p : Payment) (bound : Nat) (e : Step) :=
  match e.what with
  | .ask t => t==title p t.amount && decide (0<t.amount ∧ t.amount≤bound)
  | .pay t d =>
    let b := p.x.file.relation
    t==title p bound && d.giver==b.debt.debtor && d.recipient==b.additional &&
    d.forKey==p.actual.uid && d.object==b.debt.object && decide (0<d.units)

def cents (e : Step) := match e.what with | .ask _ => 0 | .pay _ d => d.units
def repaid : List Step → Nat
  | [] => 0
  | e::es => cents e+repaid es
inductive Collected : List Step → Nat → Prop where
  | none : Collected [] 0
  | ask {i d u t es n} : Collected es n → Collected (⟨i,d,u,.ask t⟩::es) n
  | pay {i d u t q es n} : Collected es n → Collected (⟨i,d,u,.pay t q⟩::es) (q.units+n)

theorem received (es n) : Collected es n ↔ repaid es=n := by
  constructor
  · intro h
    induction h with
    | none => rfl
    | ask _ ih => simp [repaid,cents,ih]
    | pay _ ih => simp [repaid,cents,ih]
  · rintro rfl
    induction es with
    | nil => exact .none
    | cons e es ih =>
      obtain ⟨i,d,u,k⟩ := e
      cases k with
      | ask t => simpa [repaid,cents] using Collected.ask (i:=i) (d:=d) (u:=u) (t:=t) ih
      | pay t q => exact Collected.pay ih

def keys (v : Mode) (p : Payment) (es : List Answer) (a : Notice.File) :=
  oldIds p.x ++ newIds p ++ (events p es).map Item.uid ++ Notice.added (separate v (Notice.seen a p.cut))

def registered (v : Mode) (p : Payment) (es : List Answer) (a : Notice.File)
    (xs : List Step) (q : Bill) (limit : Nat) (complete : Evidence) :=
  let old := keys v p es a
  let debt := p.x.file.relation.debt
  complete==.yes && q.deal==debt.deal && q.what==title p q.what.amount &&
    decide (0<q.what.amount ∧ q.what.amount+repaid xs≤limit) &&
    p.cut.earlier q.time && decide (q.uid∉old) && (p.x.file.papers q.uid).isNone &&
    Trace.ordered xs && xs.all (fun e => e.deal==debt.deal && receipt p limit e &&
      p.cut.earlier e.time && e.time.earlier q.time && e.uid != q.uid &&
      decide (e.uid∉old) && (p.x.file.papers e.uid).isNone)

def Filed (v : Mode) (p : Payment) (es : List Answer) (a : Notice.File)
    (xs : List Step) (q : Bill) (limit : Nat) (complete : Evidence) :=
  let old := keys v p es a
  let debt := p.x.file.relation.debt
  complete=.yes ∧ q.deal=debt.deal ∧ q.what=title p q.what.amount ∧
    0<q.what.amount ∧ (∃ n,Collected xs n ∧ q.what.amount+n≤limit) ∧
    p.cut.earlier q.time=true ∧ q.uid∉old ∧ p.x.file.papers q.uid=none ∧
    Trace.Admissible xs ∧ ∀ e∈xs,e.deal=debt.deal ∧ receipt p limit e=true ∧
      p.cut.earlier e.time=true ∧ e.time.earlier q.time=true ∧ e.uid≠q.uid ∧
      e.uid∉old ∧ p.x.file.papers e.uid=none

theorem filed (v p es a xs q n ok) :
    registered v p es a xs q n ok=true ↔ Filed v p es a xs q n ok := by
  have empty {α : Type} (z : Option α) : z.isNone=true ↔ z=none := by cases z <;> simp
  simp [registered,Filed,received,empty,List.all_eq_true,Trace.ordered_iff,and_assoc]

def oppose (x : Start) (w : Clock) (v : Mode) (h : Warning.Horizon) (p : Payment)
    (es : List Answer) (a : Notice.File) (xs : List Step) (q : Bill) (ok : Evidence)
    (m : Objection) := do
  let .recourse t ← effect x w p es | none
  if registered v p es a xs q t.amount ok && belongs p m then
    (attend v h p es a).map (fun b => (t.amount-repaid xs,power b m.heldThen))
  else none

theorem answer (x w v h p es a xs q ok m k b) :
    oppose x w v h p es a xs q ok m=some (k,b) ↔
      ∃ t,effect x w p es=some (.recourse t) ∧ Filed v p es a xs q t.amount ok ∧
        Earlier p m ∧ ∃ done,attend v h p es a=some done ∧
          k=t.amount-repaid xs ∧ b=power done m.heldThen := by
  cases e : effect x w p es with
  | none => simp [oppose,e]
  | some z =>
    cases z with
    | exhausted => simp [oppose,e]
    | security => simp [oppose,e]
    | recourse t =>
      cases g : registered v p es a xs q t.amount ok <;>
        cases l : belongs p m <;> cases u : attend v h p es a <;>
        simp [oppose,e,←filed,←related,g,l,u,Option.bind]
      exact ⟨fun a => ⟨a.1.symm,a.2.symm⟩,fun a => ⟨a.1.symm,a.2.symm⟩⟩

theorem preserved (x w v h p es a xs q ok m k b)
    (res : oppose x w v h p es a xs q ok m=some (k,b)) :
    Earlier p m ∧ q.what=title p q.what.amount ∧ 0<q.what.amount ∧ q.what.amount≤k ∧
    ∃ f, balance x w p es p.x.file.relation.debt.units=some f ∧
      repaid xs+k=f.used ∧ f.used≤p.actual.what.units ∧ f.used≤p.x.demand.what.amount ∧
      f.used≤p.x.file.relation.bound ∧
      (b=.yes ↔ attend v h p es a=some false ∧ m.heldThen=.yes) := by
  obtain ⟨t,r,⟨_,_,id,pos,⟨u,col,sum⟩,_⟩,old,d,seen,rfl,rfl⟩ := (answer ..).mp res
  obtain ⟨_,f,bal,_,rfl⟩ := (recourse ..).mp r
  have k := (received ..).mp col
  have h1 := (intact _ _ _ _ _ _ bal).2.2.2
  obtain ⟨_,_,y,good,_⟩ := (book ..).mp bal
  have h2 := (availableAmount _ _ _ _ _ good).2.2.1
  change q.what.amount+u≤f.used at sum
  refine ⟨old,id,pos,?_,f,bal,?_,?_,h1.2.2.1,Nat.le_trans h1.2.2.1 h2,?_⟩
  · change q.what.amount≤f.used-repaid xs;omega
  · change repaid xs+(f.used-repaid xs)=f.used;omega
  · omega
  · cases d <;> simp [power,seen]
end Dogma.Secondary.Correspondence.Settlement.Writ
