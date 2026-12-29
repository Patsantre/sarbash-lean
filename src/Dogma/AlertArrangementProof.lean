import Dogma.AlertArrangement
set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement
open Transfer
open Transfer.Collateral (Case titleOf)

def earlierRule (b : Case) (f : File) (w : Basis) (v : View) (q : Bond) (d : Defect) :=
  match v with
  | .byDefect r => oppose .objection w r f d b.payment b.claim b.paid b.reading b.clauses q b.cut
  | .byRequest => Demand.consider w f d b.payment b.claim b.paid b.reading b.clauses q b.cut

theorem issuedRule (b f p w v q a) (h : offer b f p w v q=some a) (d : Defect) :
    earlierRule b (governing f p) w v q d=some (excludedBy w v (atPayment (governing f p)) d) := by
  obtain ⟨_,k,⟨z,j,x⟩,_⟩ := (issued ..).mp h
  obtain ⟨bd,titleOk,y⟩ := (Papers.convey_iff ..).mp j
  have g := (title ..).mpr y
  cases v
  · exact (oppose_iff ..).mpr ⟨k,bd,titleOk,⟨z,g,x⟩,rfl⟩
  exact (Demand.considered ..).mpr ⟨k,bd,titleOk,⟨z,g,x⟩,rfl⟩

theorem demands (w v f d) (x : excludedBy w v f d=true) : d∈needs w f := by
  have need : due w f d=true := by
    cases v with
    | byDefect r => exact ((excluded ..).mp x).2.2.1
    | byRequest => exact ((Bool.and_eq_true ..).mp (((Bool.and_eq_true ..).mp x).1)).2
  have inList : d∈f.issues := by
    simp [due] at need
    exact need.1.2
  simp [needs,List.mem_filter,inList,need]

theorem sanctions (b f p w v q a) (h : offer b f p w v q=some a) (d : Defect) :
    d∈a.lostIssues ↔ earlierRule b (governing f p) w v q d=some true := by
  rw [issuedRule _ _ _ _ _ _ _ h]
  obtain ⟨_,_,_,rfl⟩ := (issued ..).mp h
  simp only [report,List.mem_filter,Option.some.injEq]
  exact ⟨And.right,fun y => ⟨(List.mem_filter.mp (demands _ _ _ _ y)).1,y⟩⟩

theorem retained (b f p w v q a) (h : offer b f (some p) w v q=some a)
    (retain : p.retain=true) : a.lostIssues=[] := by
  obtain ⟨_,_,_,rfl⟩ := (issued ..).mp h
  exact survive _ _ _ retain

theorem onPayment (b f p w v q a) (h : offer b f p w v q=some a) :
    f.stop.through b.cut=true ∧ q.creditor=f.p.obligation.additional ∧
    q.debtor=f.p.obligation.debt.debtor ∧ q.units=b.payment.paid.attributed := by
  have u := issuedRule _ _ _ _ _ _ _ h ⟨0,f.stop⟩
  cases v with
  | byRequest =>
    have m := Demand.amount _ _ _ _ _ _ _ _ _ _ _ u
    cases p <;> exact m
  | byDefect r =>
    have m := afterPayment _ _ _ _ _ _ _ _ _ _ _ _ _ u
    cases p <;> exact m

theorem obligation (b f w v q a) (h : offer b f none w v q=some a) (d : Defect) :
    d∈a.mustTell ↔
      notice w (atPayment f).p f.stop f.letters f.joined=true ∧
        d∈f.issues ∧ d.available.earlier f.stop=true := by
  obtain ⟨_,_,_,rfl⟩ := (issued ..).mp h
  simp [report,needs,due,governing,List.mem_filter,and_assoc,and_left_comm,and_comm]
  <;> simp [atPayment,and_assoc,and_left_comm,and_comm]

theorem omission (b f p w v q a) (h : offer b f p w v q=some a) (d : Defect) :
    d∈a.notTold ↔ d∈a.mustTell ∧
      returned (atPayment f) d.available d.id f.told=false := by
  obtain ⟨_,_,_,rfl⟩ := (issued ..).mp h
  cases p <;> simp [report,pending,governing,List.mem_filter]
  <;> intro _ <;> rfl
end Dogma.Personal.Alert.Arrangement
