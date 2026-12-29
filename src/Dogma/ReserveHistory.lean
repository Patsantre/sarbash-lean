import Dogma.ReserveSteps
set_option autoImplicit false
namespace Dogma.Reserve.Steps

def progress (p : Pact) (f : Policy) (b : Book) : History → Option Book
  | [] => some b
  | e::es => (applyEvent p f b e).bind (fun y => progress p f y es)

def Follows (p : Pact) (f : Policy) (b : Book) : History → Book → Prop
  | [],y => b=y
  | e::es,y => ∃ z, Allowed p f b e z ∧ Follows p f z es y

theorem history (p f b xs y) : progress p f b xs=some y ↔ Follows p f b xs y := by
  induction xs generalizing b with
  | nil => simp [progress,Follows]
  | cons a xs ih =>
    simp only [progress,Option.bind_eq_some,Follows,ih,exact]

theorem kept {p f w b xs y} (ok : sound w b) (h : Follows p f b xs y) : sound w y := by
  induction xs generalizing b with
  | nil => simpa [←show b=y from h] using ok
  | cons a xs ih =>
    rw [Follows] at h
    obtain ⟨z,i,j⟩ := h
    exact ih (safe ((exact ..).mpr i) ok) j

def sliceAt (xs : History) (t : Moment) := xs.filter (fun e => e.time.through t)
def evaluate (p : Pact) (w : Wire) (f : Policy) (xs : History) (t : Moment) :=
  let now := sliceAt xs t
  if given p w t && t.through p.untilDay && Trace.ordered now &&
      now.all (fun e => e.deal==p.deal && w.time.earlier e.time) then
    progress p f (start w) now
  else none

def Plan (p : Pact) (w : Wire) (f : Policy) (xs : History) (t : Moment) (y : Book) :=
  given p w t=true ∧ t.through p.untilDay=true ∧ Trace.Admissible (sliceAt xs t) ∧
  (∀ e ∈ xs, e.time.through t=true → e.deal=p.deal ∧ w.time.earlier e.time=true) ∧
  Follows p f (start w) (sliceAt xs t) y

theorem reports (p w f xs t y) : evaluate p w f xs t=some y ↔ Plan p w f xs t y := by
  have g : ((sliceAt xs t).all (fun e => e.deal==p.deal && w.time.earlier e.time))=true ↔
      (∀ e ∈ xs, e.time.through t=true → e.deal=p.deal ∧ w.time.earlier e.time=true) := by
    simp [sliceAt,List.mem_filter,and_imp]
  have k (test : Bool) (a : Option Book) : (if test then a else none)=some y ↔
      test=true ∧ a=some y := by cases test <;> simp
  simp only [evaluate,Plan,k,Bool.and_eq_true,Trace.ordered_iff,g,history,and_assoc]

theorem funds {p w f xs t y} (h : evaluate p w f xs t=some y) :
    y.cash+y.freed=w.sent+y.added ∧ y.payable<y.cash := by
  obtain ⟨a,_,_,_,u⟩ := (reports ..).mp h
  have pos := ((given_iff ..).mp a).2.2.2.2.2.2.2.2.2
  exact kept (by simp [sound,start,pos]) u

theorem known {p w f xs t y} (h : evaluate p w f xs t=some y)
    (a b : Entry) (m : a ∈ xs) (n : b ∈ xs) (u : a.time.through t=true) (v : b.time.through t=true)
    (id : a.uid=b.uid) : a=b := by
  have ordered := ((reports ..).mp h).2.2.1
  exact Trace.unique_id ordered (List.mem_filter.mpr ⟨m,u⟩) (List.mem_filter.mpr ⟨n,v⟩) id
end Dogma.Reserve.Steps
