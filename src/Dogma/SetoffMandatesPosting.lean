import Dogma.SetoffMandatesBook
import Dogma.PublicOffset





set_option autoImplicit false
namespace Dogma.Offset.Mandates
open Delegated Delegated.Terms Delegated.Terms.Prospect.Draft.Apart

def opening (b : Book) : Bal :=
  ⟨b.claims.passive.b.units,b.claims.active.b.units,b.cash,0⟩

def post (w : Window) (a : Acts) (m : Mode) (v : Reading) (s : Size) (b : Book)
    (cut : Moment) (x : Bal) : Option Answer :=
  if x=opening b then (records w a m v s b cut).head? else none

theorem unique {w a m v s b cut z w' a' m' u}
    (h : z ∈ records w a m v s b cut) (g : u ∈ records w' a' m' v s b cut) : z=u := by
  obtain ⟨e,d⟩ := Terms.oneAnswer z u (List.mem_filter.mp h).1 (List.mem_filter.mp g).1
  have r := ((records_iff ..).mp h).2.1.trans ((records_iff ..).mp g).2.1.symm
  cases z
  cases u
  simp_all only [Answer.mk.injEq]

theorem post_iff (w a m v s b cut x z) : post w a m v s b cut x=some z ↔
    x=opening b ∧ Result w a m v s b cut z := by
  rw [← records_iff]
  unfold post
  split
  · next p =>
    rw [and_iff_right p]
    cases e : records w a m v s b cut with
    | nil => simp
    | cons y ys =>
      change some y=some z ↔ _
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact List.mem_cons_self ..
      · intro g
        have h : y ∈ records w a m v s b cut := by rw [e]; exact List.mem_cons_self ..
        rw [←e] at g
        exact unique h g
  · next p => simp [p]

theorem declined (w a m v s b cut x) : post w a m v s b cut x=none ↔
    ¬ ∃ z, x=opening b ∧ Result w a m v s b cut z := by
  simp only [← post_iff]
  cases post w a m v s b cut x <;> simp

theorem debit {w a m v s b cut x z} (h : post w a m v s b cut x=some z) :
    Consumed x z.balance b.claims.notice.what.amount ∧
    z.balance.cash=b.cash ∧ z.balance.net=amount b.claims ∧
    z.balance.left+z.balance.net+z.balance.cash=b.original.units ∧
    z.balance.counter+z.balance.net=b.claims.active.b.units := by
  obtain ⟨rfl,g⟩ := (post_iff ..).mp h
  have j := (List.mem_filter.mp ((records_iff ..).mpr g)).1
  have cons := Terms.conserved j
  refine ⟨?_,cons⟩
  obtain ⟨_,_,y,_,_,_,_,c,_,_,r⟩ := g.1
  obtain ⟨n,i,p,l,k,_,e,f⟩ := c
  rw [r]
  exact ⟨n,i,p,l,k,rfl,e,f⟩



theorem noReplay {w a m v s b cut x z} (h : post w a m v s b cut x=some z)
    (w' a' m' v' s' b' cut') : post w' a' m' v' s' b' cut' z.balance=none := by
  obtain ⟨n,pos,_,_,_,_,e,_⟩ := (debit h).1
  have ne : z.balance ≠ opening b' := by
    intro eq
    have zero : z.balance.net=0 := congrArg Bal.net eq
    omega
  simp [post,ne]

def applyOnce (w : Window) (a : Acts) (m : Mode) (v : Reading) (s : Size)
    (b : Book) (cut : Moment) (x : Bal) :=
  ((post w a m v s b cut x).map Answer.balance).getD x

theorem idempotent (w a m v s b cut x) :
    applyOnce w a m v s b cut (applyOnce w a m v s b cut x) =
      applyOnce w a m v s b cut x := by
  cases h : post w a m v s b cut x with
  | none => simp [applyOnce,h]
  | some z => simp [applyOnce,h,noReplay h]



theorem remainder {w a m v s b cut x z} (h : post w a m v s b cut x=some z)
    {cap next} (g : close z.balance cap=some next) :
    next.left+next.net+next.cash=b.original.units ∧
    next.counter+next.net=b.claims.active.b.units ∧
    0 < next.net-z.balance.net ∧ next.net-z.balance.net ≤ min (min z.balance.left z.balance.counter) cap := by
  obtain ⟨_,_,_,p,q⟩ := debit h
  obtain ⟨_,_,_,_,_,_,_,_⟩ := (consume_iff ..).mp g
  omega




def book (u : Public.Packet) : Book := ⟨u.pair.passive.b,[],u.pair⟩

def compare (u : Public.Packet) (a : Acts) (m : Mode) (v : Reading) (s : Size) :=
  let b := book u
  let proposed := post .sendReceipt a m v s b (Public.asOf u) (opening b)
  (Revision.Integrated.evaluate u.entry Revision.Integrated.strict,
    if Public.strip u && Public.evidence u then
      proposed.bind fun z => if z.balance.net=u.posted then some z else none
    else none)

theorem compare_iff (u a m v s z) :
    (compare u a m v s).1 = Revision.Integrated.evaluate u.entry Revision.Integrated.strict ∧
    ((compare u a m v s).2=some z ↔ Public.Strip u ∧ Public.Documents u ∧
      Result .sendReceipt a m v s (book u) (Public.asOf u) z ∧ z.balance.net=u.posted) := by
  have test (p : Option Answer) :
      (p.bind fun y => if y.balance.net=u.posted then some y else none)=some z ↔
        p=some z ∧ z.balance.net=u.posted := by
    cases p with
    | none => simp
    | some y =>
      simp only [Option.bind,Option.some.injEq]
      split <;> simp_all <;> intro he <;> cases he <;> assumption
  constructor
  · rfl
  simp only [compare]
  split
  · next h =>
    simp only [Bool.and_eq_true,Public.strip_iff,Public.evidence_iff] at h
    simp only [test,post_iff,h.1,h.2,true_and]
  · next h =>
    simp only [Bool.and_eq_true,Public.strip_iff,Public.evidence_iff] at h
    exact ⟨(fun e => by cases e),fun ⟨p,q,_⟩ => False.elim (h ⟨p,q⟩)⟩

end Dogma.Offset.Mandates
