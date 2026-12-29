import Dogma.WaitingTransfer




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Scope
open Company Redress.Delay

inductive Reading where
  | whole
  | portions (divisible : Evidence) (sheet : Notice → Option (Nat × Nat))

def counts (f : File) (t : Moment) (a : Notice) :=
  a.document==f.g.document && f.g.signed.through a.entry.time && verified f.p t a.entry

theorem counts_iff (f t a) : counts f t a=true ↔ Reply f t a := by
  simp [counts,Reply,verified,Proved,personKnown,and_assoc]

def relevantTo (r : Reading) (n : Nat) (a : Notice) :=
  match r with
  | .whole => true
  | .portions _ d => (d a).any fun (u : Nat × Nat) => decide (u.1≤n ∧ n<u.2)

def Contains (r : Reading) (n : Nat) (a : Notice) :=
  match r with
  | .whole => True
  | .portions _ d => ∃ u, d a=some u ∧ u.1≤n ∧ n<u.2

theorem relevant_iff (r n a) : relevantTo r n a=true ↔ Contains r n a := by
  cases r with
  | whole => simp [relevantTo,Contains]
  | portions b d => cases h : d a <;> simp [relevantTo,Contains,h,Option.any]

def described (r : Reading) (f : File) (t : Moment) :=
  match r with
  | .whole => true
  | .portions b d => b==Evidence.yes && f.notices.all fun a => !counts f t a ||
      (d a).any fun (u : Nat × Nat) => decide (u.1<u.2 ∧ u.2≤f.p.bond.units)

def Described (r : Reading) (f : File) (t : Moment) :=
  match r with
  | .whole => True
  | .portions b d => b=Evidence.yes ∧ ∀ a∈f.notices, Reply f t a →
      ∃ u, d a=some u ∧ u.1<u.2 ∧ u.2≤f.p.bond.units

theorem described_iff (r f t) : described r f t=true ↔ Described r f t := by
  cases r with
  | whole => simp [described,Described]
  | portions b d =>
    have h (a : Notice) : (!counts f t a ||
        (d a).any (fun u => decide (u.1<u.2 ∧ u.2≤f.p.bond.units)))=true ↔
        (Reply f t a → ∃ u, d a=some u ∧ u.1<u.2 ∧ u.2≤f.p.bond.units) := by
      rw [← counts_iff]
      cases counts f t a <;> cases d a <;> simp [Option.any]
    simp only [described,Described,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,h]

def focus (r : Reading) (f : File) (n : Nat) : File :=
  match r with
  | .whole => f
  | .portions b d => {f with notices:=f.notices.filter (relevantTo (.portions b d) n)}

def Entitled (r : Reading) (f : File) (n : Nat) (t : Moment) :=
  f.basis=.document ∧ Face f t ∧ f.p.lawException=false ∧
    f.p.handedByPrincipal=false ∧ f.p.named ∉ f.p.agreementNames ∧
    ¬∃ a ∈ f.notices, Contains r n a ∧ Reply f t a

theorem right_iff (r f n t) : Right (focus r f n) t ↔ Entitled r f n t := by
  cases r with
  | whole => simp [focus,Right,Entitled,Contains]
  | portions b d => simp [Right,Entitled,focus,List.mem_filter,relevant_iff,Reply,
      Face,Plain, Signed,and_assoc]

theorem received_iff (r f n t) : received (focus r f n) t=true ↔
    ∃ a∈f.notices, Contains r n a ∧ Reply f t a := by
  rw [reply_iff]
  cases r <;> simp [focus,Contains,List.mem_filter,Reply,relevant_iff,and_assoc]

end Dogma.Verification.CitizenWait.Share.Scope
