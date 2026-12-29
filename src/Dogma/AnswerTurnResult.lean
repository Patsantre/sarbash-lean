import Dogma.AnswerTurnFile


set_option autoImplicit false
namespace Dogma.Secondary.AnswerTurn
open Means Means.Instant Means.Instant.Several Offset Correspondence



def adjust (v : Means.Reading) (a : Story) (n : Nat) (r : Outcome) : Outcome :=
  let o := a.facts.principal.b.units
  let u := r.cash+r.net
  {r with gate:=n,unpaidPart:=unpaid o n u,limits:=amounts v o n u r.available 0 a.relation.bound}

def evaluate (p : Effect) (v : Means.Reading) (a : Story) (b : Cut) : Option Outcome :=
  if disciplined a b then do
    let n ← preliminaryAt p (series a b)
    let r ← Several.run v (file a b)
    some (adjust v a n r)
  else none

theorem adjust_output (v a b n m s) :
    adjust v a n (output v (file a b) m s)=output v (file a b) n s := rfl

theorem evaluate_iff (p v a b r) :
    evaluate p v a b=some r ↔ ∃ n s, FactsAt p a b n s ∧ output v (file a b) n s=r := by
  have guard (d : Bool) (x : Option Outcome) :
      (if d then x else none)=some r ↔ d=true ∧ x=some r := by cases d <;> simp
  simp only [evaluate,guard,bind,Option.bind_eq_some,Several.run_iff,
    Option.some.injEq,projections_iff]
  constructor
  · rintro ⟨k,n,g,_,⟨m,s,h,rfl⟩,e⟩
    exact ⟨n,s,⟨k,g,m,h⟩,e⟩
  · rintro ⟨n,s,⟨k,g,m,h⟩,rfl⟩
    exact ⟨k,n,g,_,⟨m,s,h,rfl⟩,rfl⟩

theorem missing_iff (p v a b) :
    evaluate p v a b=none ↔ ¬∃ n s, FactsAt p a b n s := by
  constructor
  · rintro h ⟨n,s,f⟩
    have k := (evaluate_iff _ v _ _ _).mpr ⟨n,s,f,rfl⟩
    rw [h] at k
    cases k
  · intro bad
    cases h : evaluate p v a b with
    | none => rfl
    | some r =>
      obtain ⟨n,s,f,_⟩ := (evaluate_iff ..).mp h
      exact (bad ⟨n,s,f⟩).elim

theorem noWitness (p v a b) (h : b.witness≠some (transcript a b)) :
    evaluate p v a b=none := by
  rw [missing_iff]
  rintro ⟨_,_,k⟩
  exact h (witnessed _ _ k.whole)

theorem sameAnswer (p v) (a : Story) (b : Cut) (xs : List Answer)
    (eq : seen xs b.demand.time=seen a.mail b.demand.time) :
    evaluate p v {a with mail:=xs} b=evaluate p v a b := by
  obtain ⟨u,w⟩ := sameCut a b xs eq
  simp only [evaluate,disciplined,u,w,adjust]

theorem futureLetter (p v) (a : Story) (b : Cut) (e : Answer)
    (later : b.demand.time.earlier e.time=true) :
    evaluate p v {a with mail:=a.mail ++ [e]} b=evaluate p v a b :=
  sameAnswer _ _ _ _ _ (future _ _ _ later)


theorem one (v a b) (ok : Well .primary (series a b)) (ord : Orderly a b)
    (h : (series a b).more=[]) :
    evaluate .keep v a b=Several.run v (file a b) := by
  have g := original .primary .receipt _ ok h
  rw [evaluate,if_pos ((disciplined_iff ..).mpr ord),originalCheck,g]
  cases e : Several.run v (file a b) with
  | none => rfl
  | some r =>
    obtain ⟨m,s,basis,rfl⟩ := (Several.run_iff ..).mp e
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,price⟩ := basis.heard
    change some (adjust v a (schedule .receipt (visibleHistory (file a b).docket.history
      (file a b).time) (file a b).time) (output v (file a b) m s)) = _
    rw [price,adjust_output]

theorem limits (v : Means.Reading) {p a b n s} (h : FactsAt p a b n s) (z : Nat) :
    (output v (file a b) n s).limits.allows z=true ↔
      ∃ x, Remaining (file a b) n s x ∧
        min a.relation.bound (access v x (maximum (file a b) s))=z :=
  fixedForm _ _ _ _ _ _ _ (amountsBound h).1 (amountsBound h).2




theorem fields_iff (p v a b cash net left n m z) :
    (∃ r, evaluate p v a b=some r ∧ r.cash=cash ∧ r.net=net ∧ r.left=left ∧
      r.gate=n ∧ r.available=m ∧ r.limits.allows z=true) ↔
    ∃ s, FactsAt p a b n s ∧ s.money a.facts.principal.b.key=cash ∧
      s.offset a.facts.principal.b.key=net ∧ left+(cash+net)=a.facts.principal.b.units ∧
      Plan (file a b) s m ∧ (∀ q, Plan (file a b) s q → q ≤ m) ∧
      ∃ x, Remaining (file a b) n s x ∧ min a.relation.bound (access v x m)=z := by
  constructor
  · rintro ⟨r,j,hc,hn,hl,hg,hm,hz⟩
    obtain ⟨i,s,k,rfl⟩ := (evaluate_iff ..).mp j
    simp only [output] at hc hn hl hg hm
    subst cash net left n m
    obtain ⟨_,old⟩ := k.single
    have best := (greatest (file a b) s _).mp rfl
    exact ⟨s,k,rfl,rfl,(Several.conservation _ old.verified _ old.posted).1,
      best.1,best.2,(limits _ k _).mp hz⟩
  · rintro ⟨s,k,rfl,rfl,pay,plan,top,x,c,h⟩
    have best := (greatest ..).mpr ⟨plan,top⟩
    rw [best] at h
    obtain ⟨_,old⟩ := k.single
    have bal := (Several.conservation _ old.verified _ old.posted).1
    have l : Register.room s (file a b).main=left :=
      Nat.add_right_cancel (bal.trans pay.symm)
    exact ⟨_,(evaluate_iff _ v _ _ _).mpr ⟨n,s,k,rfl⟩,rfl,rfl,l,rfl,best.symm,
      (limits v k z).mpr ⟨x,c,h⟩⟩

theorem intact (p v a b r) (ok : evaluate p v a b=some r) :
    r.left+(r.cash+r.net)=a.facts.principal.b.units ∧ r.available ≤ r.left ∧
    r.gate ≤ a.request.what.amount ∧
    (∀ x, r.unpaidPart.has x ↔ Course a.facts.principal.b.units r.gate
      (r.cash+r.net) 0 x x) ∧ (∃ z, r.limits.allows z=true) ∧
    ∀ z, r.limits.allows z=true → z ≤ r.left ∧ z ≤ r.gate ∧ z ≤ a.relation.bound := by
  obtain ⟨n,s,k,rfl⟩ := (evaluate_iff ..).mp ok
  obtain ⟨_,u⟩ := k.single
  obtain ⟨d,f⟩ := amountsBound k
  have le := gate_le p _ k.whole
  rw [(extent_iff p _ n k.whole).mpr k.reason] at le
  refine ⟨(Several.conservation _ u.verified _ u.posted).1,Nat.min_le_left ..,le,
    fun x => unpaid_iff _ _ _ _ d f,⟨_,(limits v k _).mpr ⟨_,(live _ _ _ 0 d f).1,rfl⟩⟩,?_⟩
  intro z q
  have l := notSpent v _ _ _ _ _ _ z d f q
  change z ≤ Register.room s (file a b).main ∧ z ≤ n ∧ _
  exact ⟨Nat.le_sub_of_add_le l.1,l.2⟩

def ask (p : Effect) (v : Means.Reading) (a : Story) (b : Cut) : Option Evidence :=
  (evaluate p v a b).map fun r => Evidence.conclude (ends r.limits) (answerAt b.demand.what.amount)



theorem answers_iff (p v a b answer) :
    (∃ e, ask p v a b=some e ∧ e.allows answer=true) ↔
    ∃ n s x, FactsAt p a b n s ∧ Remaining (file a b) n s x ∧
      (answer=true ↔ Allowed v (file a b) s x b.demand.what.amount) := by
  simp only [ask,Option.map_eq_some',Evidence.conclude_iff]
  constructor
  · rintro ⟨_,⟨r,j,rfl⟩,y⟩
    obtain ⟨n,s,k,rfl⟩ := (evaluate_iff ..).mp j
    obtain ⟨z,m,t⟩ := (ends_iff ..).mp ((Evidence.conclude_iff ..).mp y)
    obtain ⟨x,c,rfl⟩ := (limits _ k _).mp m
    obtain ⟨_,u⟩ := k.single
    exact ⟨n,s,x,k,c,by rw [allowed_iff v (file a b) s x b.demand.what.amount u.verified.link.2.2.2.2.2.2.1,
      ←t,answerAt,decide_eq_true_eq]; rfl⟩
  · rintro ⟨n,s,x,k,c,h⟩
    obtain ⟨_,u⟩ := k.single
    rw [allowed_iff v (file a b) s x b.demand.what.amount u.verified.link.2.2.2.2.2.2.1] at h
    refine ⟨_,⟨_,(evaluate_iff _ v _ _ _).mpr ⟨n,s,k,rfl⟩,rfl⟩,
      (Evidence.conclude_iff ..).mpr ((ends_iff ..).mpr ⟨_,(limits v k _).mpr ⟨x,c,rfl⟩,?_⟩)⟩
    cases answer <;> simp [answerAt] at h ⊢ <;> exact h


theorem covered_iff {p a b n s} (k : FactsAt p a b n s) :
    (∀ v z, (output v (file a b) n s).limits.allows z=true → z=0) ↔
      Plan (file a b) s (min n (Register.room s (file a b).main)) := by
  obtain ⟨d,f⟩ := amountsBound k
  constructor
  · intro block
    obtain ⟨_,u⟩ := k.single
    obtain ⟨_,_,_,_,_,_,_,_,_,_,est,_⟩ := u.heard
    have pos : 0<a.relation.bound := est.2.2.2.2.2.1
    have high : Remaining (file a b) n s (min n (Register.room s (file a b).main)) :=
      (live _ _ _ 0 d f).2
    have zero := block .uncovered _ ((limits _ k _).mpr ⟨_,high,rfl⟩)
    rw [plan_iff]
    simp only [access] at zero
    omega
  · intro full v z h
    obtain ⟨x,c,rfl⟩ := (limits _ k _).mp h
    have l := same _ _ _ _ _ _ c
    refine Several.barrier v (file a b) s x ?_
    rw [plan_iff] at full ⊢
    simp only [Register.room] at full
    unfold Several.used at l
    omega



theorem compareReadings (v a b r) (h : evaluate .keep v a b=some r) :
    ∃ q, evaluate .replace v a b=some q ∧ q.gate ≤ r.gate ∧ q.cash=r.cash ∧
      q.net=r.net ∧ q.left=r.left ∧ q.available=r.available := by
  obtain ⟨n,s,f,rfl⟩ := (evaluate_iff ..).mp h
  let m := gate .replace (series a b)
  have f' : FactsAt .replace a b m s :=
    ⟨f.orderly,f.whole,(extent_iff _ _ _ f.whole).mp rfl,f.single⟩
  have le : m ≤ n := by
    rcases Nat.eq_zero_or_pos m with zero|pos
    · exact zero ▸ Nat.zero_le _
    apply (f.reason m pos).mpr
    obtain ⟨bound,late|⟨e,x,u,d,t,k,_⟩⟩ := (f'.reason m pos).mp (Nat.le_refl _)
    · exact ⟨bound,.inl late⟩
    · exact ⟨bound,.inr ⟨e,x,u,d,t,k,.inl rfl⟩⟩
  exact ⟨_,(evaluate_iff _ v _ _ _).mpr ⟨m,s,f',rfl⟩,le,rfl,rfl,rfl,rfl⟩



theorem futureReceipt (p v) (a : Story) (b : Cut) (e : Answer) (u : Moment)
    (later : b.demand.time.earlier u=true) :
    evaluate p v {a with mail:=a.mail ++ [{e with what:={e.what with received:=some u}}]} b =
    evaluate p v {a with mail:=a.mail ++ [{e with what:={e.what with received:=none}}]} b := by
  have hidden : u.through b.demand.time=false := by
    cases k : u.through b.demand.time with
    | false => rfl
    | true =>
      simp only [Moment.through_iff,Moment.before_iff] at k later
      omega
  let first := {e with what:={e.what with received:=some u}}
  let second := {e with what:={e.what with received:=none}}
  have eq (xs : List Answer) :
      seen (xs ++ [first]) b.demand.time=seen (xs ++ [second]) b.demand.time := by
    induction xs with
    | nil =>
      cases send : e.time.through b.demand.time <;>
        simp [seen,first,second,send,Correspondence.known,Option.filter,hidden]
    | cons x xs ih =>
      unfold seen at *
      cases k : x.time.through b.demand.time <;> simp [List.filter,k,ih]
  exact sameAnswer p v {a with mail:=a.mail ++ [second]} b _ (eq a.mail)

end Dogma.Secondary.AnswerTurn
