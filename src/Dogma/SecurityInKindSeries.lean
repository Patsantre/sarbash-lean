import Dogma.SecurityInKind
import Dogma.Distinct
import Dogma.PromiseDelivered

set_option autoImplicit false
namespace Dogma.SecurityInKind
open Cession




structure Book where
  balance : Right
  room : Nat
  awards : List Award
  deriving Repr, DecidableEq

def ids (x : Act) : List Key :=
  x.raw.delivery.uid :: match x.stage with
    | .accepted d _ => [d.uid]
    | _ => []

def put (z : Award) (b : Book) : Book := {b with awards:=z::b.awards}

def postAll (v : Reading) (c : Cover) (t : Moment) (r : Right) (used : Nat) :
    List Act → Option Book
  | [] => some ⟨r,c.cap-used,[]⟩
  | x::xs => (assess v c r used x t).bind fun z =>
      (postAll v c t z.share.prior (used + z.share.acquired.b.units) xs).map (put z)

inductive Accounted (v : Reading) (c : Cover) (t : Moment) :
    Right → Nat → List Act → Book → Prop
  | empty (r : Right) (n : Nat) : Accounted v c t r n [] ⟨r,c.cap-n,[]⟩
  | next {r n x z xs b} (first : Entitled v c r n x t z)
      (rest : Accounted v c t z.share.prior (n+x.raw.attributed) xs b) :
      Accounted v c t r n (x::xs) (put z b)

theorem postAll_iff (v c t r n xs b) :
    postAll v c t r n xs = some b ↔ Accounted v c t r n xs b := by
  constructor
  · induction xs generalizing r n b with
    | nil =>
      intro h
      rw [postAll,Option.some.injEq] at h
      exact h ▸ .empty _ _
    | cons x xs ih =>
      intro h
      rw [postAll,Option.bind_eq_some] at h
      obtain ⟨z,g,a⟩ := h
      obtain ⟨q,p,rfl⟩ := Option.map_eq_some.mp a
      rw [(extent g).2.1] at p
      exact .next ((assess_iff ..).mp g) (ih _ _ _ p)
  · intro h
    induction h with
    | empty => rfl
    | next first _ ih =>
      have g := (assess_iff ..).mpr first
      rw [postAll,g]
      dsimp only [Option.bind]
      rw [(extent g).2.1,ih]
      rfl

def chronicle (xs : List Act) := xs.map (fun x => (posted x).delivery)

def series (v : Reading) (c : Cover) (r : Right) (t : Moment) (xs : List Act) :=
  if Trace.ordered (chronicle xs) && Many.distinct (xs.bind ids) then
    postAll v c t r 0 xs
  else none

theorem series_iff (v c r t xs b) :
    series v c r t xs = some b ↔ Trace.Admissible (chronicle xs) ∧
      Many.Distinct (xs.bind ids) ∧ Accounted v c t r 0 xs b := by
  unfold series
  split
  · rename_i h
    simp only [Bool.and_eq_true,Trace.ordered_iff,Many.distinct_iff] at h
    simp only [postAll_iff,h.1,h.2,true_and]
  · rename_i h
    simp only [Bool.and_eq_true,Trace.ordered_iff,Many.distinct_iff] at h
    exact iff_of_false (by intro g; cases g) (fun z => h ⟨z.1,z.2.1⟩)

def amount : List Act → Nat
  | [] => 0
  | x::xs => x.raw.attributed + amount xs

def acquired : List Award → Nat
  | [] => 0
  | z::zs => z.share.acquired.b.units + acquired zs

theorem sums {v c t r n xs b} (a : Accounted v c t r n xs b) (room : n ≤ c.cap) :
    b.balance.b.units + amount xs = r.b.units ∧
    n + amount xs + b.room = c.cap ∧ acquired b.awards = amount xs ∧
    b.awards.length = xs.length ∧ b.balance.b.creditor = r.b.creditor ∧
    b.balance.b.debtor = r.b.debtor ∧ b.balance.b.object = r.b.object ∧
    b.balance.terms = r.terms := by
  induction a with
  | empty => simp [amount,acquired]; omega
  | @next r n x z xs b h _ ih =>
    obtain ⟨_,eq,e,_,_⟩ := extent ((assess_iff ..).mpr h)
    obtain ⟨i,j,k,l,m,o,p,q⟩ := ih (bounds h.2.1).2.2
    have u := h.2.2.2.1.1
    rw [u] at m o p q
    simp only [put,amount,acquired,List.length_cons]
    exact ⟨by omega,by omega,by omega,by omega,m,o,p,q⟩

theorem conservation {v c r t xs b} (h : series v c r t xs = some b) :
    b.balance.b.units + amount xs = r.b.units ∧ amount xs + b.room = c.cap ∧
    acquired b.awards = amount xs ∧ b.awards.length = xs.length ∧
    b.balance.b.creditor = r.b.creditor ∧ b.balance.b.debtor = r.b.debtor ∧
    b.balance.b.object = r.b.object ∧ b.balance.terms = r.terms := by
  simpa only [Nat.zero_add] using sums ((series_iff ..).mp h).2.2 (Nat.zero_le _)



theorem grows {v c t r n xs b} (h : Accounted v c t r n xs b) :
    ∀ (ys : List Act) (x : Act) (zs : List Act), xs = ys ++ (x::zs) → amount ys < amount xs := by
  induction h with
  | empty =>
    intro ys x zs e
    cases ys <;> cases e
  | @next _ _ a _ xs _ g _ ih =>
    intro ys x zs e
    cases ys with
    | nil =>
      have p := (extent ((assess_iff ..).mpr g)).1
      simp only [amount]
      omega
    | cons y ys =>
      obtain ⟨rfl,f⟩ := List.cons.inj e
      exact Nat.add_lt_add_left (ih ys x zs f) _

theorem exhausted {v c r t xs b} (h : series v c r t xs = some b)
    (stop : b.balance.b.units = 0 ∨ b.room = 0) (x : Act) (zs : List Act) (later : Moment) :
    series v c r later (xs ++ (x::zs)) = none := by
  cases g : series v c r later (xs ++ (x::zs)) with
  | none => rfl
  | some q =>
    have lt := grows ((series_iff ..).mp g).2.2 xs x zs rfl
    obtain ⟨a,d,_⟩ := conservation h
    obtain ⟨e,f,_⟩ := conservation g
    omega

private theorem suffixDistinct (ys zs : List Key)
    (h : Many.Distinct (ys ++ zs)) : Many.Distinct zs := by
  induction ys with
  | nil => exact h
  | cons y ys ih => cases h with | cons _ tail => exact ih tail

private theorem disjoint (ys zs : List Key) (h : Many.Distinct (ys ++ zs))
    (k : Key) (a : k ∈ ys) : k ∉ zs := by
  induction ys with
  | nil => cases a
  | cons y ys ih =>
    cases h with
    | cons fresh tail =>
      rcases List.mem_cons.mp a with rfl | mem
      · exact fun bad => fresh (Joint.append.mpr (.inr bad))
      · exact ih tail mem



theorem noReplay (v c r t) (ys : List Act) (x : Act) (zs : List Act)
    (k : Key) (a : k ∈ ids x) (d : k ∈ zs.bind ids) :
    series v c r t (ys ++ (x::zs)) = none := by
  cases h : series v c r t (ys ++ (x::zs)) with
  | none => rfl
  | some b =>
    have u := ((series_iff ..).mp h).2.1
    rw [List.append_bind] at u
    have m := suffixDistinct _ _ u
    exact False.elim (disjoint (ids x) (zs.bind ids) m k a d)





namespace FromPromise

structure Record where
  document : Personal.Promise.Cover
  principal : Personal.File
  char : Kind
  terms : Replacement.Attributes
  rules : Replacement.Limits
  special : Personal.Promise.Natural.Terms
  prior : List (Item Delivery)
  currency : Key
  damages : Option Nat
  exceptions : List Personal.Exceptions.Clause

def before (f : Record) (x : Act) :=
  Personal.Promise.Natural.read f.document f.principal x.raw.delivery.time f.prior
    f.special f.currency f.damages

def remaining (f : Record) (n : Nat) : Right :=
  ⟨{f.principal.debt with units:=n},f.char,f.terms⟩

def security (f : Record) (n : Nat) : Cover :=
  ⟨.surety f.document.guaranty .inKind,f.principal.debt,f.principal.debt.object,n,f.rules⟩

def verify (f : Record) (x : Act) (a : Personal.Promise.Natural.Answer) :=
  f.document.spent == 0 && a.special.isSome &&
    (f.prior.all fun y => y.time.earlier x.raw.delivery.time && decide (y.uid ∉ ids x)) &&
    Personal.Exceptions.retains .literal f.document.guaranty .title f.exceptions == some true

def evaluate (f : Record) (x : Act) (t : Moment) :=
  (before f x).bind fun a =>
    if verify f x a then
      let n := a.account.openAmount
      (assess .material (security f n) (remaining f n) 0 x t).map (fun z => (a,z))
    else none

def Premises (f : Record) (x : Act) (a : Personal.Promise.Natural.Answer) :=
  f.document.spent = 0 ∧
  f.special.agreed = .yes ∧ f.special.possible = .yes ∧
  Personal.Promise.Natural.Authorized f.document f.principal x.raw.delivery.time ∧
  f.document.guaranty.totalPaymentLimit = none ∧
  (∃ n, Received f.principal.debt x.raw.delivery.time f.prior n ∧ n < f.principal.debt.units ∧
    a.special = some ⟨f.document.guaranty.creditor,f.document.guaranty.surety,
      f.document.guaranty.id,f.principal.debt.key,f.principal.debt.object,f.principal.debt.units-n⟩) ∧
  (∀ y ∈ f.prior, y.time.earlier x.raw.delivery.time = true ∧ y.uid ∉ ids x) ∧
  Personal.Exceptions.retains .literal f.document.guaranty .title f.exceptions = some true

theorem verify_iff (f x a) (h : before f x = some a) :
    verify f x a = true ↔ Premises f x a := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists,
    List.all_eq_true,decide_eq_true_eq,Premises,and_assoc]
  constructor
  · rintro ⟨n,⟨s,q⟩,u,v⟩
    obtain ⟨a,b,c,d,i,e,p,rfl⟩ :=
      (Personal.Promise.Natural.stillOwed _ _ _ _ _ _ _ _ _ h).mp q
    exact ⟨n,a,b,c,d,⟨i,e,p,q⟩,u,v⟩
  · rintro ⟨n,_,_,_,_,⟨_,_,_,q⟩,u,v⟩
    exact ⟨n,⟨_,q⟩,u,v⟩

theorem evaluate_iff (f x t a z) :
    evaluate f x t = some (a,z) ↔
      before f x = some a ∧ Premises f x a ∧
      Entitled .material (security f a.account.openAmount)
        (remaining f a.account.openAmount) 0 x t z := by
  simp only [evaluate,Option.bind_eq_some]
  constructor
  · rintro ⟨b,g,w⟩
    split at w
    · rename_i ok
      obtain ⟨z',j,e⟩ := Option.map_eq_some.mp w
      cases e
      exact ⟨g,(verify_iff _ _ _ g).mp ok,(assess_iff ..).mp j⟩
    · cases w
  · rintro ⟨g,p,u⟩
    refine ⟨a,g,?_⟩
    rw [if_pos ((verify_iff _ _ _ g).mpr p)]
    exact Option.map_eq_some.mpr ⟨z,(assess_iff ..).mpr u,rfl⟩

theorem account {f x t a z} (h : evaluate f x t = some (a,z)) :
    ∃ n, Received f.principal.debt x.raw.delivery.time f.prior n ∧
      n + z.share.acquired.b.units + z.share.prior.b.units = f.principal.debt.units ∧
      z.share.acquired.b.creditor = f.document.guaranty.surety ∧
      z.share.acquired.b.debtor = f.principal.debt.debtor := by
  obtain ⟨g,⟨_,_,_,_,_,⟨n,prev,lt,_⟩,_⟩,u⟩ := (evaluate_iff ..).mp h
  obtain ⟨_,⟨m,rec,b⟩,_⟩ := (Personal.Promise.Natural.read_iff ..).mp g
  have eq := ((Dogma.received_iff ..).mpr prev).symm.trans ((Dogma.received_iff ..).mpr rec)
  have bal : a.account.openAmount = f.principal.debt.units - n := by
    rw [←(settle_iff ..).mpr b,←eq]
    rfl
  have sum : z.share.acquired.b.units + z.share.prior.b.units = a.account.openAmount :=
    (extent ((assess_iff ..).mpr u)).2.2.1
  have who : f.document.guaranty.surety = x.move.next := u.1.2.2.2.2.2.1.2.1
  refine ⟨n,prev,by omega,?_⟩
  rw [u.2.2.2.1.2.1]
  exact ⟨who.symm,rfl⟩

end FromPromise
end Dogma.SecurityInKind
