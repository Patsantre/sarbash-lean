import Dogma.PersonalOffer
import Dogma.Verification
set_option autoImplicit false
namespace Dogma.Foreign.PersonalOffer
open Actor

structure Result where
  seen : Option Choice
  authorized : Option Bool
  due : Option Demand
  deriving DecidableEq, Repr
def result (v : Reading) (t : Tender) (c : Option Choice) :=
  let a := residual t (c==some .accept)
  Result.mk c (c.map (fun x => decide (x∈options v t)))
    (Verification.stillOwed t.frame.principal a)

def single : List (Item Response) → Option (Option Choice)
  | [] => some none
  | [x] => some (some x.what.act)
  | _ => none
def messages (t : Tender) (d : Moment) :=
  t.frame.directions.filter fun x => x.time.through d

def available (t : Tender) (d : Moment) (xs : List (Item Response)) :=
  let ys := xs.filter (fun x => x.time.through d)
  let ds := messages t d
  t.frame.proposal.time.through d && Trace.ordered ys && Trace.ordered ds &&
    ds.all (fun a => a.uid != t.frame.proposal.uid) &&
    ys.all (fun x => x.uid != t.frame.proposal.uid &&
      ds.all (fun a => x.uid != a.uid))
def judge (v t d xs) :=
  if scope v t && available t d xs then
    (single (given t d xs)).map (result v t)
  else none

theorem record (v t d xs z) :
    judge v t d xs=some z ↔ Established v t ∧ available t d xs=true ∧
      ∃ c, single (given t d xs)=some c ∧ result v t c=z := by
  unfold judge
  split <;> rename_i h <;> simp only [Bool.and_eq_true,scope_iff] at h
  · simp [Option.map_eq_some',h.1,h.2]
  · apply iff_of_false (by simp)
    exact fun u => h ⟨u.1,u.2.1⟩

theorem distinct (v t d xs z) (ok : judge v t d xs=some z)
    (x) (e : x∈xs) (u : x.time.through d=true)
    (a) (g : a∈t.frame.directions) (seen : a.time.through d=true) :
    x.uid≠a.uid ∧ a.uid≠t.frame.proposal.uid := by
  have y := ((record ..).mp ok).2.1
  simp only [available,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,and_assoc] at y
  have m : a ∈ messages t d := List.mem_filter.mpr ⟨g,seen⟩
  exact ⟨(y.2.2.2.2 x (List.mem_filter.mpr ⟨e,u⟩)).2 a m,y.2.2.2.1 a m⟩

theorem originally (v t d xs z b) (ok : judge v t d xs=some z)
    (q : z.due=some b) : b.byWhom=t.frame.principal.creditor ∧
    b.against=t.frame.principal.debtor ∧ b.against≠t.frame.proposal.what.giver ∧
    b.quantity=t.frame.principal.units -
      (if z.seen=some .accept then t.frame.proposal.what.units else 0) ∧
    0<b.quantity := by
  obtain ⟨h,_,c,_,rfl⟩ := (record ..).mp ok
  obtain ⟨_,_,a,m,_,_,_⟩ := h
  obtain ⟨p,rfl⟩ := (Verification.remains ..).mp q
  have r : t.frame.remote=true := (remote_iff ..).mpr a
  have s : t.frame.same=true := (same_iff ..).mpr m
  exact ⟨rfl,rfl,Ne.symm a.1,by simp [result,residual,taken,r,s,settle],p⟩

theorem accepted (v t d xs z) (ok : judge v t d xs=some z) (k : z.seen=some .accept) :
    z.due=Verification.stillOwed t.frame.principal
      (settle t.frame.principal.units t.frame.proposal.what.units) ∧ z.authorized=some true := by
  obtain ⟨h,_,c,_,rfl⟩ := (record ..).mp ok
  have right := (accept ..).mpr h
  obtain ⟨_,_,a,m,_,_,_⟩ := h
  change c=some .accept at k
  simp [result,k,right,residual,taken,(remote_iff ..).mpr a,(same_iff ..).mpr m]

theorem allAccepted (v t d xs z) (ok : judge v t d xs=some z) (k : z.seen=some .accept)
    (a : t.frame.proposal.what.units=t.frame.principal.units) :
    z.due=none ∧ z.authorized=some true := by
  simpa [a,Verification.stillOwed,settle] using accepted v t d xs z ok k

theorem refusal (v t d xs z) (ok : judge v t d xs=some z) (k : z.seen=some .decline) :
    z.due=some t.frame.principal.answer ∧
    (z.authorized=some true ↔ ∃ s,s∈t.selectPerson) := by
  obtain ⟨h,_,c,_,rfl⟩ := (record ..).mp ok
  change c=some .decline at k
  have ans : 0<t.frame.principal.units := by
    have s := h.2.2.2.1
    have p : 0<t.frame.proposal.what.units := s.1.2.2.2
    exact Nat.lt_of_lt_of_le p s.2
  simp [result,k,Verification.stillOwed,residual,taken,settle,Nat.ne_of_gt ans,
    decline,h,Bond.answer]

end Dogma.Foreign.PersonalOffer
