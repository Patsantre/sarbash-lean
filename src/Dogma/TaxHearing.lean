import Dogma.TaxPetition



set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Tax.Petition

def filed (v : Reading) (f : File) (w : Window) (l : Loss) (x : Quantified) (q : Demand) :=
  f.issue && f.act.all (fun j => q.filed.earlier j.known) && canAsk v f w l x q

def fits (q : Demand) (r : Record.Status) :=
  match r with
  | .awaitingAct _ _ => true
  | .adjudicated n k => decide (n-k≤q.requested)

def process (v : Reading) (f : File) (w : Window) (l : Loss) (x : Quantified) (q : Demand) :=
  if filed v f w l x q then
    (Ledger.consider f w l x.testimony).filter (fits q)
  else none

theorem hearing (v f w l x q z) :
    process v f w l x q=some z ↔
      f.issue=true ∧ f.act.all (fun j => q.filed.earlier j.known)=true ∧
      canAsk v f w l x q=true ∧ Ledger.consider f w l x.testimony=some z ∧ fits q z=true := by
  cases a : Ledger.consider f w l x.testimony <;>
    simp only [process,Defects.if_result,Option.filter,Option.bind,a,Option.some.injEq,
      filed,Bool.and_eq_true,and_assoc] <;> simp
  intro _ _ _
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨rfl,b⟩
  · rintro ⟨rfl,b⟩
    exact ⟨b,rfl⟩

theorem before (v f w l x q n z) (p : f.act=none) :
    process v f w l x q=some (.awaitingAct n z) ↔
      f.issue=true ∧ canAsk v f w l x q=true ∧
      Ledger.supportedAt f w l x.testimony=true ∧
      occurs .both .included f.terms f.matter w.cut=true ∧
      Record.initial f w [l] none=some n ∧ waiting .claimant f n w.seen=z := by
  rw [hearing,Ledger.noAct _ _ _ _ _ _ p]
  simp [p,Option.all,fits]

theorem after (v f w l x q n k) (p : k<n) :
    process v f w l x q=some (.adjudicated n k) ↔
      f.issue=true ∧ f.act.all (fun j => q.filed.earlier j.known)=true ∧
      canAsk v f w l x q=true ∧
      Ledger.supportedAt f w l x.testimony=true ∧
      Reduced .claimant .causal f w [l] none n k ∧ n-k≤q.requested := by
  rw [hearing,Ledger.exact _ _ _ _ _ _ p]
  simp only [fits,decide_eq_true_eq,and_assoc]

theorem ceiling (v f w l x q n k) (p : k<n)
    (h : process v f w l x q=some (.adjudicated n k)) :
    0<n-k ∧ n-k≤q.requested ∧ q.requested≤x.testimony.proof.amount ∧
      x.testimony.proof.amount≤l.gross := by
  obtain ⟨_,_,m,_,_,c⟩ := (after _ _ _ _ _ _ _ _ p).mp h
  obtain ⟨_,_,o,_,b⟩ := (asks _ _ _ _ _ _).mp m
  have g := (evidence _ _ _ _ _ o).2.2.1
  cases v <;> simp only at b <;> omega

end Dogma.Indemnify.Increase.Tax.Petition
