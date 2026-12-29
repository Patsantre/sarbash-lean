import Dogma.SecuritiesSequenceLaw
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.SecuritiesPerformance.Sequence
open Cession (Right)
open SecurityInKind



def resolve (t : Moment) : Request → Option Book
  | .standard v c r xs => series v c r t xs
  | .securities f us => read f t us

def Valid (t : Moment) (b : Book) : Request → Prop
  | .standard v c r xs => Recorded t b (.standard v c r xs)
  | .securities f us => Order f t us ∧ Course f t 0 us b

theorem resolve_iff (t q b) : resolve t q=some b ↔ Valid t b q := by
  cases q with
  | standard => exact series_iff ..
  | securities => exact read_iff ..

def combine (t : Moment) (used : List Key) : List Request → Option (List Book)
  | [] => some []
  | q::qs =>
    if apart used q qs then do
      let b ← resolve t q
      let bs ← combine t used qs
      return b::bs
    else none

inductive Joint (t : Moment) (used : List Key) : List Request → List Book → Prop
  | nil : Joint t used [] []
  | cons {q qs b bs} (fresh : Apart used q qs) (here : Valid t b q)
      (rest : Joint t used qs bs) : Joint t used (q::qs) (b::bs)

theorem combine_iff (t used qs bs) :
    combine t used qs=some bs ↔ Joint t used qs bs := by
  constructor
  · induction qs generalizing bs with
    | nil => intro h; cases Option.some.inj h; exact .nil
    | cons q qs ih =>
      rw [combine]
      split
      · rename_i ok
        intro h
        obtain ⟨b,p,y⟩ := Option.bind_eq_some.mp h
        obtain ⟨rest,u,e⟩ := Option.bind_eq_some.mp y
        cases Option.some.inj e
        exact .cons ((apart_iff ..).mp ok) ((resolve_iff ..).mp p) (ih _ u)
      · intro h; contradiction
  · intro h
    induction h with
    | nil => rfl
    | cons g p _ ih =>
      rw [combine, if_pos ((apart_iff ..).mpr g), (resolve_iff ..).mpr p]
      simp only [bind,Option.bind,ih,Option.pure_def]

def result (i : Input) := combine i.cut i.reserved i.books

theorem result_iff (i bs) : result i=some bs ↔ Joint i.cut i.reserved i.books bs :=
  combine_iff ..

def Prior : Request → Prop
  | .standard .. => True
  | .securities f us => Earlier f us

theorem oldLine (t q) (h : Prior q) : resolve t q=q.read t := by
  cases q with
  | standard => rfl
  | securities f us => exact oldAnswer h

theorem earlier (t used qs) (h : ∀ q∈qs, Prior q) :
    result ⟨t,qs,used⟩=evaluate ⟨t,qs,used⟩ := by
  change combine t used qs=readAll t used qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have b := ih fun r m => h r (List.mem_cons_of_mem _ m)
    rw [combine,readAll,oldLine _ _ (h q (by simp)),b]

theorem scope {t used qs bs} (h : Joint t used qs bs) (q) (m : q∈qs) :
    ∃ b∈bs, Valid t b q := by
  induction h with
  | nil => contradiction
  | cons _ v _ ih =>
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨_,.head _,v⟩
    · obtain ⟨b,g,e⟩ := ih k; exact ⟨b,.tail _ g,e⟩

theorem separated (t used) (pre : List Request) (q : Request) (tail : List Request) (h : ¬ Apart used q tail) :
    result ⟨t,pre ++ q::tail,used⟩=none := by
  cases v : result ⟨t,pre ++ q::tail,used⟩ with
  | none => rfl
  | some bs =>
    have ok := (result_iff ..).mp v
    clear v
    exfalso
    change Joint t used (pre ++ q::tail) bs at ok
    induction pre generalizing bs with
    | nil => cases ok with | cons g _ _ => exact (h g).elim
    | cons a pre ih => cases ok with | cons _ _ rest => exact ih _ rest

theorem keys (t) (used : List Key) (pre : List Request) (q : Request) (tail : List Request) (k) (m : k ∈ q.keys)
    (n : k ∈ used ∨ k ∈ tail.bind Request.keys) :
    result ⟨t,pre ++ q::tail,used⟩=none :=
  separated _ _ _ _ _ (fun a => n.elim (a.1 k m).1 (a.1 k m).2)

theorem funds (t used) (pre : List Request) (q : Request) (tail : List Request) (a) (m : a ∈ q.funds) (n : a ∈ tail.bind Request.funds) :
    result ⟨t,pre ++ q::tail,used⟩=none :=
  separated _ _ _ _ _ (fun p => p.2 a m n)

end Dogma.SecuritiesPerformance.Sequence
