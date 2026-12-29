import Dogma.RenewalConsent




set_option autoImplicit false
namespace Dogma.Renewal.Security.Statement

structure History where
  original : Terms
  paid : List (Item Delivery)
  closed : Evidence
  deriving DecidableEq, Repr

def amount (h : History) (p : Pact) := volume h.original.b p.effective h.paid

def matched (h : History) (p : Pact) :=
  h.closed==Evidence.yes && Trace.ordered h.paid &&
  (h.paid.all fun e => e.time.earlier p.effective && h.original.b.direct e) &&
  p.first=={h.original with b:={h.original.b with units:=h.original.b.units-amount h p}} &&
  decide (0<p.first.b.units)

theorem exact (h p) : matched h p=true ↔
    h.closed=.yes ∧ Trace.Admissible h.paid ∧
    (∀ e ∈ h.paid, e.time.earlier p.effective=true ∧ Qualifies h.original.b e) ∧
    p.first={h.original with b:={h.original.b with units:=h.original.b.units-amount h p}} ∧
    0<p.first.b.units := by simp [matched,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]
theorem remainder (h p) (m : matched h p=true) :
    0<p.first.b.units ∧ p.first.b.units+amount h p=h.original.b.units ∧
    Received h.original.b p.effective h.paid (amount h p) := by
  obtain ⟨_,_,_,q,g⟩ := (exact ..).mp m
  refine ⟨g,?_,(received_iff ..).mp rfl⟩
  have u := congrArg (fun t : Terms => t.b.units) q
  dsimp only at u
  omega

def supported (h : History) (a : Assent) := !a.anyRemainder || a.original==h.original
def evidence (h : History) (x : File) := {x with consents:=x.consents.filter (supported h)}
def result (h : History) (r : Reading) (p : Pact) (t : Moment) (x : File) :=
  if matched h p then some (effectAt .signatories r p t (evidence h x)) else none

theorem admitted (h r p t x)
    (g : Within r p t x) (o : x.otherRule=.ordinary) (j : x.agreedByPair=true)
    (u : p.first.b.debtor≠x.item.relation.provider) :
    result h r p t x=some .linked ↔ matched h p=true ∧
      ∃ a ∈ x.consents, (a.anyRemainder=true → a.original=h.original) ∧ Assents p x.item a := by
  have b := (outsideParty r p t (evidence h x) g o j u).1
  unfold result
  cases matched h p <;> simp [b]
  simp only [evidence,List.mem_filter,supported,Bool.or_eq_true,Bool.not_eq_true,beq_iff_eq,
    and_assoc]
  have k (a : Assent) : ((!a.anyRemainder)=true ∨ a.original=h.original) ↔
      (a.anyRemainder=true → a.original=h.original) := by cases a.anyRemainder <;> simp
  simp only [k]

theorem limited (h r p t x z) (k : result h r p t x=some z) :
    p.first.b.units≤h.original.b.units ∧ amount h p<h.original.b.units := by
  unfold result at k
  split at k
  · rename_i m
    obtain ⟨a,b,_⟩ := remainder _ _ m
    omega
  contradiction
end Dogma.Renewal.Security.Statement
