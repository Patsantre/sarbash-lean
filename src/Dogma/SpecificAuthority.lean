import Dogma.Chapter01




set_option autoImplicit false
namespace Dogma.Origin.Specific

inductive Source where | contract | statute
  deriving Repr, DecidableEq

structure Scope where
  actor : Person
  original : Option Bond
  change : Change
  deriving Repr, DecidableEq

structure Power where
  kind : Source
  scope : Scope
  deriving Repr, DecidableEq

def authorizes (ps : List Power) (w : Scope) (s : Source) :=
  ps.any (fun x => x.scope == w && x.kind == s)

theorem power_iff (ps : List Power) (w : Scope) (s : Source) :
    authorizes ps w s=true ↔ ⟨s,w⟩ ∈ ps := by
  simp only [authorizes,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨k,v⟩,h,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,h,rfl,rfl⟩



def reverse (w : Scope) (c : Option Bond) (qualified : Bool) :=
  match w.original,c with
  | some b,some d =>
    if qualified && d.key != b.key && d.debtor == b.creditor && d.creditor == b.debtor &&
       d.object == b.object && d.conduct == Mode.doAct && b.conduct == Mode.doAct
    then d.units else 0
  | _,_ => 0

def action (ps : List Power) (w : Scope) (c : Option Bond) (ok : Bool) : Action :=
  let l := authorizes ps w .statute
  let a := authorizes ps w .contract
  ⟨.single w.actor l a,l,a,reverse w c ok⟩

def perform (ps : List Power) (w : Scope) (c : Option Bond := none) (ok := false) :=
  applyAction (action ps w c ok) w.original w.change

theorem another (ps : List Power) (x : Person) (b : Bond) (other : b.debtor ≠ x) :
    perform ps ⟨x,none,.create b⟩=some (.established b) ↔
    b.debtor ≠ b.creditor ∧ (⟨.statute,⟨x,none,.create b⟩⟩ ∈ ps ∨ ⟨.contract,⟨x,none,.create b⟩⟩ ∈ ps) ∧
      b.basis=.unilateral ∧ 0<b.units := by
  rw [perform,action_iff]
  simp [Permitted,Formation,action,Binds,power_iff,other,and_assoc]

theorem price (ps : List Power) (x : Person) (b : Bond) (n : Nat) :
    perform ps ⟨x,some b,.replacePrice n⟩=some (.altered {b with units:=n}) ↔
    b.debtor ≠ b.creditor ∧ (x=b.debtor ∨ x=b.creditor) ∧
    (⟨.contract,⟨x,some b,.replacePrice n⟩⟩ ∈ ps ∨ ⟨.statute,⟨x,some b,.replacePrice n⟩⟩ ∈ ps) ∧
    money b.object=true ∧ b.conduct=.doAct ∧ 0<b.units ∧ 0<n ∧ n≠b.units := by
  rw [perform,action_iff]
  simp [Permitted,CanChange,action,power_iff,and_assoc]

structure Proposal where
  version : Nat
  link : Option Bond
  term : Change
  deriving Repr, DecidableEq

def byAgreement (m : Assembly) (a : Proposal) (link : Option Bond) (x : Change) :=
  if a.version == m.draft && a.link == link && a.term == x then
    applyAction ⟨.bilateral m,false,false,0⟩ link x
  else none

theorem accepted (m : Assembly) (a : Proposal) (link : Option Bond) (x : Change)
    (e : Effect) :
    byAgreement m a link x=some e ↔
    a.version=m.draft ∧ a.link=link ∧ a.term=x ∧
    Permitted ⟨.bilateral m,false,false,0⟩ link x e := by
  unfold byAgreement
  split <;> simp_all [action_iff,Bool.and_eq_true,beq_iff_eq,and_assoc]

def otherBond := {b with debtor:=30,basis:=.unilateral}
def permissions : List Power :=
  [⟨.statute,⟨10,none,.create otherBond⟩⟩,⟨.contract,⟨10,some b,.release⟩⟩]

theorem swaps :
    perform permissions ⟨10,none,.create otherBond⟩=some (.established otherBond) ∧
    perform permissions ⟨10,none,.create {otherBond with debtor:=31}⟩=none ∧
    perform permissions ⟨11,none,.create otherBond⟩=none ∧
    perform permissions ⟨10,some b,.release⟩=some .ended ∧
    perform permissions ⟨10,some b,.replacePrice 7⟩=none ∧
    perform permissions ⟨10,some {b with key:=8},.release⟩=none ∧
    byAgreement both ⟨1,some b,.replacePrice 6⟩ (some b) (.replacePrice 7)=none ∧
    byAgreement both ⟨1,some b,.replacePrice 6⟩ (some b) (.replacePrice 6)=
      some (.altered {b with units:=6}) := by decide



def meeting (m : Assembly) (xs : List Proposal) (b : Option Bond) (x : Change) :=
  match xs.filter (fun a => a.version==m.draft) with
  | [a] => byAgreement m a b x
  | _ => none
theorem meeting_iff (m) (xs : List Proposal) (b x e) : meeting m xs b x=some e ↔
    xs.filter (fun a => a.version==m.draft)=[⟨m.draft,b,x⟩] ∧
    Permitted ⟨.bilateral m,false,false,0⟩ b x e := by
  cases h : xs.filter (fun a => a.version==m.draft) with
  | nil => simp [meeting,h]
  | cons a l => cases l <;> cases a <;> simp [meeting,h,accepted,and_assoc]
theorem oneText (m xs b x e d y q) (a : meeting m xs b x=some e) (c : meeting m xs d y=some q) :
    b=d ∧ x=y ∧ e=q := by
  have h := ((meeting_iff ..).mp a).1.symm.trans ((meeting_iff ..).mp c).1
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,rfl,Option.some.inj (a.symm.trans c)⟩
theorem versions :
    let p := Proposal.mk 1 (some b) (.replacePrice 7)
    let q := {p with term:=.release}
    let work := some {b with object:=.work 3}
    meeting both [p,q] (some b) .release=none ∧
    meeting both [p,q] (some b) (.replacePrice 7)=none ∧
    meeting both [p,{q with version:=2}] (some b) (.replacePrice 7)=some (.altered {b with units:=7}) ∧
    meeting both [{p with link:=work}] work (.replacePrice 7)=none ∧
    perform [⟨.contract,⟨10,work,.replacePrice 7⟩⟩] ⟨10,work,.replacePrice 7⟩=none := by
  repeat' first | apply And.intro | rfl

theorem selfDirected :
    let self := {b with creditor:=b.debtor}
    let create := {self with basis:=.unilateral}
    meeting both [⟨1,some self,.release⟩] (some self) .release=none ∧
    meeting both [⟨1,none,.create self⟩] none (.create self)=none ∧
    perform [] ⟨10,none,.create create⟩=none ∧
    perform [⟨.contract,⟨10,some self,.replacePrice 7⟩⟩] ⟨10,some self,.replacePrice 7⟩=none ∧
    meeting both [⟨1,some b,.release⟩] (some b) .release=some .ended := by decide

end Dogma.Origin.Specific
