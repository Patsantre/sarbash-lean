import Dogma.PaymentRanks




set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks
open Refund (Case denominator)



inductive Method where
  | proportional
  | excess
  | retain
  deriving DecidableEq, Repr

structure Pool where
  divisor : Nat
  own : Nat
  perWeight : Nat
  deriving DecidableEq, Repr

def other (c : Case) := denominator c - c.weight c.payer

def pool (c : Case) (base : Nat) : Method → Pool
  | .proportional => ⟨denominator c,expense c*c.weight c.payer,expense c⟩
  | .excess =>
    let w := denominator c
    let p := expense c*w
    let q := base*c.weight c.payer
    ⟨w*other c,min p q*other c,p-q⟩
  | .retain => ⟨1,expense c,0⟩



def Ratio (c : Case) (base : Nat) (m : Method) (u : Pool) : Prop :=
  match m with
  | .proportional => u.divisor=denominator c ∧ u.own=expense c*c.weight c.payer ∧
      u.perWeight=expense c
  | .excess => u.divisor=denominator c*other c ∧
      u.own=min (expense c*denominator c) (base*c.weight c.payer)*other c ∧
      u.perWeight + min (expense c*denominator c) (base*c.weight c.payer)=
        expense c*denominator c
  | .retain => u.divisor=1 ∧ u.own=expense c ∧ u.perWeight=0

theorem pool_iff (c base m u) : pool c base m=u ↔ Ratio c base m u := by
  cases u
  cases m <;> simp only [pool,Pool.mk.injEq,Ratio] <;> omega

theorem excess_iff (c base) :
    0 < (pool c base .excess).perWeight ↔ base*c.weight c.payer < expense c*denominator c :=
  by simp only [pool]; omega

def returned (c : Case) (u : Pool) (i : Person) := paid c.returns c.cut i*u.divisor
def kept (c : Case) (u : Pool) (i : Person) := if c.payer==i then u.own else 0
def claim (c : Case) (u : Pool) (i : Person) :=
  if c.payer==i then 0 else u.perWeight*c.weight i
def unpaid (c : Case) (u : Pool) (i : Person) := claim c u i - returned c u i

def valid (c : Case) (m : Method) (u : Pool) :=
  Refund.separate c && decide (0<u.divisor) &&
  c.form.header.members.all fun i =>
    decide ((m=.retain ∨ 0<c.weight i) ∧ returned c u i≤claim c u i)

def Valid (c : Case) (m : Method) (u : Pool) :=
  Refund.separate c=true ∧ 0<u.divisor ∧
  ∀ i ∈ c.form.header.members, (m=.retain ∨ 0<c.weight i) ∧
    returned c u i≤claim c u i

theorem valid_iff (c m u) : valid c m u=true ↔ Valid c m u := by
  simp only [valid,Valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]

abbrev Row := Nat × Nat × Nat

def portion (c : Case) (base : Nat) (m : Method) (i : Person) : Option Row :=
  let u := pool c base m
  if valid c m u && decide (i ∈ c.form.header.members)
  then some (kept c u i,unpaid c u i,u.divisor) else none

def Entitlement (c : Case) (base : Nat) (m : Method) (i : Person) (k a d : Nat) :=
  i ∈ c.form.header.members ∧ ∃ u, Ratio c base m u ∧ Valid c m u ∧
    d=u.divisor ∧ (if i=c.payer then k=u.own ∧ a=0
      else k=0 ∧ a+paid c.returns c.cut i*d=u.perWeight*c.weight i)

theorem portion_iff (c b m i k a d) :
    portion c b m i=some (k,a,d) ↔ Entitlement c b m i k a d := by
  simp only [Entitlement,←pool_iff,exists_eq_left',portion]
  generalize pool c b m=u
  split
  · rename_i h
    simp only [Bool.and_eq_true,valid_iff,decide_eq_true_eq] at h
    have bound := (h.1.2.2 i h.2).2
    simp only [h.2,h.1,true_and,Option.some.injEq,Prod.mk.injEq,kept,unpaid]
    by_cases e : i=c.payer
    · simp [e,claim,eq_comm,and_comm,and_left_comm,and_assoc]
    · simp only [claim,returned,beq_iff_eq,e,Ne.symm e,if_false] at bound ⊢
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,by omega⟩
      · rintro ⟨rfl,rfl,j⟩; exact ⟨rfl,by omega,rfl⟩
  · rename_i h
    simp only [Bool.and_eq_true,valid_iff,decide_eq_true_eq] at h
    exact ⟨(fun g => by cases g),fun g => False.elim (h ⟨g.2.1,g.1⟩)⟩

theorem names {x r} (h : Facts x r) :
    x.c.form.parts.map Part.who=x.c.form.header.members ∧
    EventKeys.Unique (x.c.form.parts.map Part.who) ∧
    x.c.payer ∈ x.c.form.parts.map Part.who := by
  obtain ⟨eq,_,_,g,_⟩ := (united_iff ..).mp h.1.1.1
  rw [eq]
  refine ⟨rfl,?_,h.2.1.1⟩
  have uniq := g.2.1
  cases uniq with | add _ t => cases t; assumption

theorem timesSum (n : Nat) (f : Part → Nat) (xs) :
    sum (fun z => n*f z) xs=n*sum f xs := by
  induction xs <;> simp [sum,Nat.mul_add, *]

theorem otherWeights {x r} (h : Facts x r) :
    sum (fun z => if x.c.payer==z.who then 0 else x.c.weight z.who) x.c.form.parts
      + x.c.weight x.c.payer=denominator x.c := by
  obtain ⟨_,u,i⟩ := names h
  have e := indicator _ x.c.payer (x.c.weight x.c.payer) u
  rw [if_pos i] at e
  conv => lhs; rhs; rw [←e]
  rw [←distribute]
  have a : ∀ z : Part, (if x.c.payer==z.who then 0 else x.c.weight z.who) +
      (if x.c.payer==z.who then x.c.weight x.c.payer else 0)=x.c.weight z.who := by
    intro z
    by_cases j : x.c.payer=z.who <;> simp [j]
  simp only [a,denominator]

theorem pool_total {x r} (h : Facts x r) {b m u} (q : Ratio x.c b m u) :
    u.own + u.perWeight*other x.c=expense x.c*u.divisor := by
  rw [←pool_iff] at q
  subst u
  have w : x.c.weight x.c.payer + other x.c=denominator x.c := by
    have j := otherWeights h
    unfold other
    omega
  cases m with
  | proportional => simp only [pool,←Nat.mul_add,w]
  | retain => simp [pool]
  | excess =>
    have v : min (expense x.c*denominator x.c) (b*x.c.weight x.c.payer) +
        (expense x.c*denominator x.c-b*x.c.weight x.c.payer)=expense x.c*denominator x.c := by omega
    simp only [pool,←Nat.add_mul,v,Nat.mul_assoc]

def received (c : Case) := total (fun _ => true) (receipts c.returns c.cut)


theorem combined {x r} (h : Facts x r) {b m u} (q : Ratio x.c b m u) (ok : Valid x.c m u) :
    sum (fun z => kept x.c u z.who) x.c.form.parts +
    sum (fun z => unpaid x.c u z.who) x.c.form.parts +
    received x.c*u.divisor = expense x.c*u.divisor := by
  obtain ⟨eq,uniq,mem⟩ := names h
  have a := indicator _ x.c.payer u.own uniq
  rw [if_pos mem] at a
  have loc (e) (p : e ∈ receipts x.c.returns x.c.cut) :
      e.what.part ∈ x.c.form.parts.map Part.who := by
    obtain ⟨_,_,_,_,_,_,g,w,_⟩ := ((Refund.movement _).mp ok.1).2.2.2 e p
    rw [eq,←g]; exact w
  have back : received x.c*u.divisor =
      sum (fun z => returned x.c u z.who) x.c.form.parts := by
    rw [Nat.mul_comm,received,←allPaid _ _ uniq loc,←timesSum]
    simp only [returned,paid,Nat.mul_comm u.divisor]
  have lines : ∀ xs : List Part, (∀ z ∈ xs, z.who ∈ x.c.form.header.members) →
      sum (fun z => unpaid x.c u z.who + returned x.c u z.who) xs =
      sum (fun z => u.perWeight*(if x.c.payer==z.who then 0 else x.c.weight z.who)) xs := by
    intro xs k
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.forall_mem_cons] at k
      rw [sum,sum,ih k.2,unpaid,Nat.sub_add_cancel (ok.2.2 _ k.1).2,claim]
      split <;> simp
  have o : sum (fun z => if x.c.payer==z.who then 0 else x.c.weight z.who) x.c.form.parts =
      other x.c := by
    have j := otherWeights h
    unfold other
    omega
  unfold kept
  rw [a,Nat.add_assoc,back,←distribute,
      lines _ (fun z k => by rw [←eq];exact List.mem_map.mpr ⟨z,k,rfl⟩),
      timesSum,o,pool_total h q]

end Dogma.Personal.Team.Book.Account.PaymentRanks
