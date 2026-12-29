import Dogma.PluralPortion
import Dogma.PluralResidual
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Plural.External.Portion
open Active

def posted (f : Pick) (es : List Line) := total (es.filter (fun e => f e.source))

theorem knownPart (x f n ws) (g : certain x n ws=true) (v) (e : Respects x ws v) :
    amount f v n ws=posted f (post x n ws) := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih =>
    simp only [certain,Bool.and_eq_true] at g
    have t := ih _ g.2 (fun a m => e a (.tail _ m))
    have a : n=0 ∨ units v w=paid x w := by
      have l := g.1
      simp only [settled,Bool.or_eq_true,beq_iff_eq] at l
      rcases l with k|k
      · exact .inl k
      · cases y : allows x w with
        | none => simp [y] at k
        | some b => right;cases b <;> simp [paid,units,y,e w (.head _) _ y]
    rcases a with a|a
    · simp [a] at t
      simp [a,post,zero,←t]
    · simp only [amount,a,post,t]
      unfold posted
      by_cases z : min n (paid x w)=0 <;> cases y : f w <;> simp [z,y,List.filter,total]

def read (x : History) (d k : Person) (f : Pick) :=
  if valid x then (ticks x.c d k).bind (fun n => fixed x f n (entries x d k)) else none

theorem characterized (x d k f a) : read x d k f=some a ↔ Valid x ∧
    ∃ n,ticks x.c d k=some n ∧
      ∀ v, Respects x (entries x d k) v → amount f v n (entries x d k)=a := by
  simp only [read,←checked]
  cases valid x <;> simp [Option.bind_eq_some,invariant]

theorem byStatement (x d k f z) (h : account x d k=some z) :
    read x d k f=some (posted f z.credited) := by
  obtain ⟨u,_,_,m,_⟩ := actual _ _ _ _ h
  obtain ⟨b,t,c⟩ := (clear ..).mp u
  exact (characterized ..).mpr ⟨(checked ..).mp b,_,t,fun v e => by rw [m,knownPart _ _ _ _ c v e]⟩

theorem noExtra (x d k f a n) (h : read x d k f=some a) (t : ticks x.c d k=some n) :
    a≤n ∧ a≤received x (entries x d k) := by
  obtain ⟨_,u,b,r⟩ := (characterized ..).mp h
  obtain rfl := Option.some.inj (b.symm.trans t)
  have s := bound f (minimum x) u (entries x d k)
  rwa [r _ (attainable ..).1,(attainable ..).2] at s

theorem samePool (x d j k f) (s : fromAll x.c=true)
    (a : about x.c d k=true) (b : about x.c j k=true) : read x d k f=read x j k f := by
  simp only [read,(payerSide _ _ _ _ s a b).1,(samePayers _ _ _ _ s a b).2]

def receiver (k : Person) (w : Wire) := w.what.recipient==k
def payer (d : Person) (w : Wire) := w.what.giver==d
end Dogma.Plural.External.Portion
