import Dogma.LossAtClosingProof
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages.Pleading




inductive Rule where | proved | effective | closing
  deriving Repr, DecidableEq

def origin (p : Petition) : Demand := {p.paper with debt:=p.original}

def filed (x : Case) (r : Reading) (ps : List Petition) :=
  Filing.docket x.security x.closing r (ps.map origin)

def use (x : Case) (v : Rule) (p : Petition) :=
  match v with
  | .proved => backed x p.paper.sent
  | .effective => (Promise.recover x.terms (claim x) p.paper.sent).isSome
  | .closing => true

def Allowed (x : Case) (p : Petition) : Rule → Prop
  | .proved => Basis x p.paper.sent
  | .effective => Promise.Within x.terms
      (Promise.Natural.damage x.original x.loss.currency 1) p.paper.sent ∧
      0<x.loss.units ∧ Promise.Natural.room x.terms
  | .closing => True

theorem use_iff (x v p) : use x v p=true ↔ Allowed x p v := by
  cases v
  · exact backed_iff ..
  · rw [use,Option.isSome_iff_exists]
    exact Promise.Natural.possible_iff ..
  · simp [use,Allowed]

def select (x : Case) (v : Rule) (ps : List Petition) := ps.filter (use x v)
def cash (x : Case) (v : Rule) (r : Reading) (ps : List Petition) :=
  resolve x .liquidation r (select x v ps)
def read (x : Case) (v : Rule) (r : Reading) (ps : List Petition) :=
  (filed x r ps,cash x v r ps)

def Owed (x : Case) (v : Rule) (r : Reading) (ps : List Petition) (n m : Nat) :=
  matching x=true ∧ Basis x (cut x) ∧
   (∃ k, Filing.docket x.security x.closing {} []=some k) ∧
   Permitted (monetary x) r (papers x .liquidation (select x v ps)) n m (.closure (account x))

theorem cash_iff (x v r ps n m) : cash x v r ps=some (n,m) ↔ Owed x v r ps n m :=
  resolved ..

theorem act_iff (x v ps d) :
    d ∈ papers x .liquidation (select x v ps) ↔
    ∃ p ∈ ps, Allowed x p v ∧ p.original=x.security.original.key ∧
      p.currency=x.loss.currency ∧ p.paper.debt=x.loss.id ∧
      x.loss.atTime.through p.paper.sent=true ∧ p.paper=d := by
  simp [papers,select,List.mem_filter,List.mem_map,relevant,use_iff,and_assoc]

theorem read_iff (x v r ps k b n m) :
    read x v r ps=(some (k,b),some (n,m)) ↔
    matchesCase x.security x.closing ∧ Windup.Record x.closing.record ∧
    x.closing.record.entry.entity=x.closing.record.obligation.debtor ∧
    Windup.Closed x.closing.record.entry x.closing.atDate x.closing.known ∧
    x.closing.noSuccessor=.yes ∧
    (∃ u, Received x.security.original (cut x) x.closing.record.settled u ∧
      x.security.original.units-u=k) ∧
    (b=true ↔ ∃ j, Saved r x.security.surety (cut x) (ps.map origin)
      (fun _ => true) .liquidation j) ∧ Owed x v r ps n m := by
  simp only [read,Prod.mk.injEq,filed,Filing.docket_iff,cash_iff,
    ←Filing.presented_iff,←Bool.eq_iff_iff,and_assoc,cut]
  rw [eq_comm (a:=b)]

theorem closing (x r ps) : cash x .closing r ps=resolve x .liquidation r ps := by
  have eq : select x .closing ps=ps := by
    unfold select
    induction ps with
    | nil => rfl
    | cons p t ih => simp [List.filter,use,ih]
  rw [cash,eq]

theorem proved (x r ps) : cash x .proved r ps=resolve x .filing r ps := by
  have h : papers x .liquidation (select x .proved ps)=papers x .filing ps := by
    unfold papers select
    have same (p) : relevant x .filing p =
        (relevant x .liquidation p && use x .proved p) := by simp [relevant,use,show (ProofDate.filing == ProofDate.liquidation)=false from rfl]
    induction ps with
    | nil => rfl
    | cons p t ih =>
      cases e : use x .proved p <;> cases k : relevant x .liquidation p <;>
        simp only [List.filter,same p,e,k] <;> simp [ih]
  simp only [cash,resolve,h]

theorem twice (x v r ps n m) :
    cash x v r (ps++ps)=some (n,m) ↔ cash x v r ps=some (n,m) := by
  have h (a b : List Petition) : select x v (a++b)=select x v a++select x v b := by
    induction a with
    | nil => simp [select]
    | cons p t ih =>
      unfold select at *
      cases e : use x v p <;> simp [List.filter,e,ih]
  rw [cash,h,once]
  rfl

end Dogma.Personal.End.General.Damages.Pleading
