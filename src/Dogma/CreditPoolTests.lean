import Dogma.CreditPool
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool
def leads (p : Proposal) (newBank : Person) :=
  budget p && match p.rows with
    | [] => false
    | (b,a)::rest => b.creditor==newBank &&
        rest.all (fun x => x.1.creditor != newBank) && decide (total rest<a)
theorem larger (p k b a rest) (h : p.rows=(b,a)::rest) (ok : leads p k=true) :
    b.creditor=k ∧ (∀ x ∈ rest, x.1.creditor≠k) ∧ p.total<2*a ∧ a≤b.units := by
  simp only [leads,h,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,
    beq_iff_eq,decide_eq_true_eq] at ok
  have u := ((Bool.and_eq_true ..).mp ok.1).2
  rw [h] at u
  obtain ⟨w,g⟩ := conserved _ _ _ u
  change a+total rest=p.total at w
  exact ⟨ok.2.1.1,ok.2.1.2,by omega,g (b,a) (List.mem_cons_self _ _)⟩

namespace Tests
def offer (a b c : Nat) (q := false) : Proposal :=
  ⟨31,10,1,40,[(bank3,a),(pact.senior,b),(pact.junior,c)],q⟩
def first := offer 40 0 0 true
def shares := offer 24 8 8
def signedBy (p : Proposal) : Marks := [(20,p),(30,p),(40,p)]
theorem three :
    accepted first (signedBy first)=true ∧ accepted shares (signedBy shares)=true ∧
    accepted shares [(20,shares),(30,shares)]=false ∧
    accepted first (signedBy shares)=false ∧
    accepted (offer 25 8 7) (signedBy shares)=false ∧
    accepted {shares with rows:=shares.rows.reverse} (signedBy shares)=false ∧
    accepted {shares with serial:=32} (signedBy shares)=false ∧
    leads shares 40=true ∧ leads (offer 20 10 10) 40=false ∧
    leads first 40=true := by decide
theorem limits :
    budget (offer 24 8 8 true)=false ∧ budget (offer 24 8 9)=false ∧
    budget (offer 24 8 7)=false ∧
    budget {shares with rows:=[({bank3 with units:=23},24),(pact.senior,8),(pact.junior,8)]}=false ∧
    binds shares (signedBy shares) 40=true ∧ binds shares (signedBy shares) 10=false ∧
    binds shares ((99,shares)::signedBy shares) 99=false := by decide
end Tests
end Dogma.Rank.Order.Pool
