import Dogma.AssignmentKind
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession
namespace Verified




structure Controls where
  checks : CheckList := {}
  limits : List (Approval × Nat) := []
  atDispatch : Bool := false

  vetoes : List Veto.Terms := []
  deriving Repr

def within (r : Controls) (n : Item Statement) :=
  r.vetoes.all (fun z => !Veto.covers z n.what)

def Within (r : Controls) (n : Item Statement) :=
  ∀ z ∈ r.vetoes, (z.byParty=none ∨ z.byParty=some n.what.fromParty) →
    (z.onClaim=none ∨ z.onClaim=some n.what.active ∨ z.onClaim=some n.what.passive) →
    n.what.amount ≤ z.above

theorem within_iff (r n) : within r n=true ↔ Within r n := by
  simp [within,Within,List.all_eq_true,← Bool.not_eq_true,Veto.covers_iff]

theorem lesser (r f s n t id) (h : Links f s n) (p : 0<n.what.amount) (g : Within r n) :
    Within r (proposed f t id 1) := by
  obtain ⟨_,_,a,_,_,_,x,y,_⟩ := h
  simp only [Within,proposed] at g ⊢
  rw [a,x,y] at g
  intro z b c d
  have := g z b c d
  omega



def ballot (x : Approval) := (x.transfer,x.voter,x.date)
def covered (r : Controls) (q : Nat) (x : Approval) :=
  r.limits.all (fun z => decide (ballot z.1 = ballot x → q ≤ z.2))

theorem independent (r q x w) : covered r q {x with waivesCost:=w} = covered r q x := rfl

def scope (r : Controls) (f : File) : CheckList :=
  let c := r.checks
  match f.price.event.cause with
  | .agreement a =>
      {c with votes:={c.votes with approvals:=c.votes.approvals.filter (covered r a.quantity)}}
  | _ => c

theorem vote_iff (r : Controls) (f : File) {a}
    (h : f.price.event.cause=.agreement a) (x : Approval) :
    x ∈ (scope r f).votes.approvals ↔
    x ∈ r.checks.votes.approvals ∧ ∀ z ∈ r.limits, z.1.transfer = x.transfer →
      z.1.voter = x.voter → z.1.date = x.date → a.quantity ≤ z.2 := by
  simp only [scope,h,List.mem_filter,covered,List.all_eq_true,decide_eq_true_eq,
    ballot,Prod.mk.injEq,and_imp]

def paidKey (f : File) :=
  match f.price.event.cause with
  | .expense _ e => some e.delivery.uid
  | _ => none

def separate (f : File) :=
  paidKey f != some f.price.event.move.id &&
    !(f.price.wire.any fun w => w.uid == f.price.event.move.id || paidKey f == some w.uid)
def fresh (f : File) (n : Item Statement) :=
  n.uid != f.price.event.move.id && paidKey f != some n.uid && !(f.price.wire.any fun w => n.uid == w.uid)
def onTime (r : Controls) (f : File) (n : Item Statement) :=
  !r.atDispatch || (f.arose.through n.time && ready f.counter n.time)
def unused (f : File) :=
  f.price.event.move.id + ((f.price.wire.map Item.uid).getD 0) + (paidKey f).getD 0 + 1

theorem separate_iff (f) :
    separate f=true ↔ paidKey f ≠ some f.price.event.move.id ∧
      ∀ w, f.price.wire=some w → w.uid ≠ f.price.event.move.id ∧ paidKey f ≠ some w.uid := by
  cases h : f.price.wire <;> simp [separate,h,Option.any,and_assoc]

theorem fresh_iff (f n) :
    fresh f n=true ↔ n.uid ≠ f.price.event.move.id ∧ paidKey f ≠ some n.uid ∧
      ∀ w, f.price.wire=some w → n.uid ≠ w.uid := by
  cases h : f.price.wire <;> simp [fresh,h,Option.any,and_assoc]

theorem spare (f t q) : fresh f (proposed f t (unused f) q)=true := by
  rw [fresh_iff]
  have a (x y z : Nat) : x+y+z+1≠x ∧ z≠x+y+z+1 ∧ x+y+z+1≠y := by omega
  change unused f ≠ _ ∧ paidKey f ≠ some (unused f) ∧ ∀ w, _ → unused f ≠ _
  refine ⟨(a _ _ _).1,?_,?_⟩
  · cases x : paidKey f with
    | none => simp
    | some n =>
      intro h
      have h1 := Option.some.inj h
      simp only [unused,x,Option.getD] at h1
      exact (a _ _ _).2.1 h1
  intro w hw
  simp only [unused,hw,Option.map,Option.getD]
  exact (a _ _ _).2.2

theorem timely_iff (r f n) :
    onTime r f n=true ↔ (r.atDispatch=true → f.arose.through n.time=true ∧ ready f.counter n.time=true) := by
  cases g : r.atDispatch <;> simp [onTime,g]

end Verified
end Dogma.Offset.Triangle.ByAssignment.Current
