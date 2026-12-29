import Dogma.IndemnityTitle



set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Indemnify.Title

def moved (f p n s e) := ((assign f p n s e).map (fun z => z.acquired.b.units)).getD 0
theorem amount (f p n s e k) (g : 0<k) :
    moved f p n s e=k ↔
    sameCase f=true ∧ f.wrongful=true ∧ f.sameLoss=true ∧
    Qualifies (obligation f.terms n) e ∧ f.damage.since.through e.time=true ∧
    min s.retained (request p n s e)=k := by
  constructor
  · unfold moved
    cases a : assign f p n s e with
    | none => simp [Ne.symm (Nat.ne_of_gt g)]
    | some z =>
      obtain ⟨h,u,v,w,d,_,_,_,r,_⟩ := (passes ..).mp a
      simp [r]
      exact fun k => ⟨h,u,v,w,d,k⟩
  rintro ⟨h,u,v,w,d,k⟩
  have a := (passes f p n s e _).mpr
    ⟨h,u,v,w,d,by omega,by omega,(Cession.split_iff ..).mp rfl⟩
  simp [moved,a,Cession.splitAt,k]
theorem bound (f p n s e) : moved f p n s e≤s.retained := by
  by_cases b : 0<moved f p n s e
  · obtain ⟨_,_,_,_,_,m⟩ := (amount f p n s e _ b).mp rfl; omega
  omega

inductive Side where | coverage | original | successor | unrelated deriving DecidableEq, Repr
def addressee (f : File) (n : Nat) (e : Item Delivery) :=
  if !f.damage.since.through e.time then Side.unrelated
  else if paid f n e then .coverage
  else if f.original.b.direct e then .original
  else if (Cession.replace f.original.b .creditor (provider f)).direct e then .successor
  else .unrelated

theorem route (f n e) : addressee f n e=.coverage ↔
    f.damage.since.through e.time=true ∧ Qualifies (obligation f.terms n) e := by
  unfold addressee
  cases d : f.damage.since.through e.time <;> cases k : paid f n e <;>
    simp [← direct_iff,← show paid f n e=(obligation f.terms n).direct e from rfl,d,k]
  split <;> try simp
  all_goals split <;> simp

def book (s : State) (n x a : Nat) (r : Side) : State :=
  match r with
  | .coverage =>
    let k := min (n-s.recovery) x
    {s with retained:=s.retained-a,moved:=s.moved+a,covered:=s.covered+k,unused:=s.unused+(x-k)}
  | .original =>
    let k := min (min s.retained x) (n-s.recovery)
    {s with retained:=s.retained-k,toVictim:=s.toVictim+k,unused:=s.unused+(x-k)}
  | .successor =>
    let k := min s.moved x
    {s with moved:=s.moved-k,toProvider:=s.toProvider+k,unused:=s.unused+(x-k)}
  | .unrelated => {s with unused:=s.unused+x}

def step (f p n s e) := book s n e.what.units (moved f p n s e) (addressee f n e)
theorem invariant (s n x a r) (h : a≤s.retained) (u : s.recovery≤n) :
    let z := book s n x a r
    z.account=s.account ∧ z.recovery≤n ∧ z.given=s.given+x ∧
      z.retained≤s.retained ∧ s.covered≤z.covered := by
  cases r <;> simp [book,State.account,State.recovery,State.given] at * <;> omega

def seen (w : Window) (es : List (Item Delivery)) :=
  es.filter fun e => e.time.through w.cut
def evidence (f : File) (w : Window) (es : List (Item Delivery)) :=
  f.sameLoss && Trace.ordered (seen w es) && f.damage.since.through w.cut && f.damage.known.through w.seen &&
    f.damage.event==f.cause.key && f.damage.currency==f.terms.currency &&
    f.damage.bearer==victim f && f.damage.restored==0 &&
    f.terms.subject==f.damage.subject &&
    own .direct f.terms.subject && w.cut.through w.seen
def review (f p w es) := do
  let n ← gross f w
  if evidence f w es && n==f.damage.gross then
    some ((seen w es).foldl (step f p n) (start f))
  else none

theorem differentLoss (f p w es) (h : f.sameLoss = false) :
    review f p w es = none := by
  cases k : gross f w <;> simp [review,k,evidence,h,bind,Option.bind]

def cash : List (Item Delivery) → Nat
  | [] => 0
  | x::xs => x.what.units + cash xs

theorem all (f p n s xs) (h : s.recovery≤n) :
    let z := xs.foldl (step f p n) s
    z.account=s.account ∧ z.recovery≤n ∧ z.given=s.given+cash xs ∧
      z.retained≤s.retained ∧ s.covered≤z.covered := by
  induction xs generalizing s with
  | nil => simp [cash,h]
  | cons e es ih =>
    have u := invariant s n e.what.units _ (addressee f n e) (bound f p n s e) h
    have a := ih _ u.2.1
    simp only [List.foldl_cons,cash,step] at *
    omega

theorem accounted (f p w es z) : review f p w es=some z ↔
    gross f w=some f.damage.gross ∧ evidence f w es=true ∧
      (seen w es).foldl (step f p f.damage.gross) (start f)=z := by
  simp only [review,bind,Option.bind_eq_some,Defects.if_result,Bool.and_eq_true,
    beq_iff_eq,Option.some.injEq,and_assoc]
  constructor
  · rintro ⟨n,k,a,rfl,b⟩; exact ⟨k,a,b⟩
  exact fun ⟨k,a,b⟩ => ⟨_,k,a,rfl,b⟩
theorem conservation (f p w es z) (h : review f p w es=some z) :
    z.retained+z.moved+z.toVictim+z.toProvider=f.original.b.units ∧
    z.covered+z.toVictim≤f.damage.gross ∧
      z.toVictim+z.toProvider+z.covered+z.unused=cash (seen w es) := by
  obtain ⟨_,_,rfl⟩ := (accounted ..).mp h
  simpa only [State.account,State.given,State.recovery,start,Nat.add_zero,Nat.zero_add] using
    (show _ ∧ _ ∧ _ from
      let i := all f p f.damage.gross (start f) (seen w es) (Nat.zero_le _)
      And.intro i.1 (And.intro i.2.1 i.2.2.1))
end Dogma.Indemnify.Title
