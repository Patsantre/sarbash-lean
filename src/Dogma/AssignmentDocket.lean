import Dogma.AssignmentTitle
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession

def available (v : Policy) (f : File) (n : Item Statement) :=
  v.clock == .received || f.arose.through n.time

def book (v : Policy) (c : CheckList) (f : File) (n : Item Statement) (t cut : Moment) :=
  (assess v c f t cut).map fun s =>
    if available v f n && permit v.law f s n t == .yes then
      (close (start f s) n.what.amount).map fun z => (s,z)
    else none

def Record (v : Policy) (c : CheckList) (f : File) (n : Item Statement)
    (t cut : Moment) (s : Share) (z : Bal) :=
  Valid v c f t cut s ∧ (v.clock = .received ∨ f.arose.through n.time = true) ∧
  Conditions v.law f s n t ∧ Consumed (start f s) z n.what.amount

theorem book_iff (v c f n t cut s z) :
    book v c f n t cut = .ok (some (s,z)) ↔ Record v c f n t cut s z := by
  have aux (x : Option Bal) (a : Share) :
      (x.map fun b => (a,b)) = some (s,z) ↔ a = s ∧ x = some z := by
    cases x <;> simp
  unfold Record
  rw [← assess_iff,←permit_iff,←consume_iff]
  cases k : assess v c f t cut with
  | error r => simp [book,k,Except.map]
  | ok x =>
    simp only [book,k,Except.map,Except.ok.injEq]
    split
    · next h =>
      rw [aux]
      simp [available] at h
      exact ⟨fun ⟨e,ok⟩ => ⟨e,h.1,e ▸ h.2,e ▸ ok⟩,
        fun ⟨e,_,_,ok⟩ => ⟨e,e.symm ▸ ok⟩⟩
    · next h =>
      simp [available] at h
      constructor
      · intro k
        cases k
      rintro ⟨rfl,a,b,_⟩
      exact False.elim (h a b)

theorem account {v c f n t cut s z}
    (ok : book v c f n t cut = .ok (some (s,z))) :
    z.cash+s.prior.b.units+z.left+z.net=f.price.initial.b.units ∧
    z.counter+z.net=f.counter.b.units ∧ z.left+z.net=s.acquired.b.units ∧
    z.cash=paid f.price ∧ 0<z.net ∧ z.net ≤ n.what.amount ∧
    (z.net=n.what.amount ∨ z.left=0 ∨ z.counter=0) ∧
    reciprocal f.counter.b s.acquired.b=false ∧ n.what.toParty ≠ f.counter.b.debtor := by
  obtain ⟨⟨_,_,_,_,a,b⟩,_,⟨l,_⟩,q,h⟩ := (book_iff ..).mp ok
  have g := (acquire_iff ..).mpr ⟨a,b⟩
  have k := (conservation _ _ _ g).1
  have fact := lost _ _ _ _ g ((links_iff ..).mpr l)
  simp only [start] at h
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,fact⟩



def under (e : Evidence) (possible : Bool) : Evidence :=
  if e = .conflict then .conflict else if possible then e else .no

theorem under_iff (e possible b) :
    (under e possible).allows b=true ↔ ∃ x, e.allows x=true ∧ (x && possible)=b := by
  rw [← show Evidence.conclude e.options (fun x => x && possible) = under e possible by
    cases e <;> cases possible <;> decide]
  simp [Evidence.conclude_iff,Evidence.option_iff]

theorem under_yes (e possible) : under e possible=.yes ↔ e=.yes ∧ possible=true := by
  cases e <;> cases possible <;> decide

def candidate (v : Policy) (f : File) (t : Moment) (s : Share) :=
  let n := proposed f t 0 f.counter.b.units
  under (permit v.law f s n t) (close (start f s) n.what.amount).isSome

def ask (v : Policy) (c : CheckList) (f : File) (t cut : Moment) :=
  (assess v c f t cut).map (candidate v f t)

theorem born {v f s n t} (k : Conditions v f s n t) :
    f.arose.through t = true ∧ n.time.through t = true := by
  obtain ⟨_,arr,_,g⟩ := k
  have ok := (Hearing.possible {} _ t).mp
    (show (Hearing.verdict {} (original f s n) t).allows true=true by rw [g];rfl)
  obtain ⟨_,_,_,_,_,_,_,_,u,a,b,_,d,_⟩ := ok
  change n.what.received=some u at a
  have eq := Option.some.inj (a.symm.trans arr)
  subst u
  exact ⟨d,b⟩

theorem candidate_iff (v f t s) :
    candidate v f t s = .yes ↔
      Conditions v.law f s (proposed f t 0 f.counter.b.units) t ∧
      ∃ z, Consumed (start f s) z f.counter.b.units := by
  simp only [← permit_iff, ← consume_iff]
  unfold candidate
  cases h : permit v.law f s (proposed f t 0 f.counter.b.units) t <;>
    cases j : close (start f s) f.counter.b.units <;>
      simp only [h,proposed] at * <;> simp [h,j,under]

end Dogma.Offset.Triangle.ByAssignment.Current
