import Dogma.CopyInventory




set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Dogma.Guarantee.PacketVerdict
open Desk
open Recourse.Inside (File text rule)
open Recourse.Inside.Copy.Inventory (put)
open Call.Bundle.Revision (Closed fill)

def verdict (d : Case) : Check :=
  if refuse d .command then some false else if clean d then some true else none

theorem negative (d : Case) : verdict d = some false ↔ refuse d .command = true := by
  cases a : refuse d .command <;> cases b : clean d <;> simp [verdict,a,b]

theorem positive (d : Case) : verdict d = some true ↔ clean d = true := by
  constructor
  · cases a : refuse d .command <;> simp [verdict,a]
  · intro h
    have n : refuse d .command ≠ true := by
      intro f
      obtain ⟨_,e,r,w⟩ := (must ..).mp f
      have g := (clear_iff d).mp h r
      simp [answer,e,w] at g
    simp [verdict,n,h]

theorem pending_iff (d : Case) : verdict d = none ↔
    (∀ r, r ∉ defects d) ∧ ∃ r, r ∈ pending d := by
  have empty (l : List Pause.Reason) : (∀ r, r ∉ l) ↔ l.isEmpty = true := by
    cases l with
    | nil => simp [List.isEmpty]
    | cons r rs => exact ⟨fun h => False.elim (h r (by simp)),fun h => by contradiction⟩
  have live (l : List Pause.Reason) : (∃ r, r ∈ l) ↔ l.isEmpty = false := by
    cases l with
    | nil => simp [List.isEmpty]
    | cons r rs => exact ⟨fun _ => rfl,fun _ => ⟨r,by simp⟩⟩
  rw [empty,live]
  cases a : (defects d).isEmpty <;> cases b : (pending d).isEmpty <;>
    simp [verdict,refuse,clean,a,b]



theorem auditFailure (d : Case) : audit d = some false ↔
    covered d = some false ∨ ∃ r ∈ rows d,
      r.page.conforms = some false ∨ face d r = some false := by
  cases e : relevant d <;>
    simp [audit,fails,e,observed,eq_comm (a := some false)]

theorem refuses (d : Case) (e : entry d = true) (r : resolved d = true) :
    verdict d = some false ↔
      matched d = false ∨ (covered d = some false ∨ ∃ a ∈ rows d,
        a.page.conforms = some false ∨ face d a = some false) ∨
      ∃ p ∈ packets d, Desk.timed d p = some false := by
  rw [negative,must,← auditFailure,← delay]
  simp only [e,true_and]
  constructor
  · rintro ⟨t,h⟩
    cases t <;> simp [checks,r] at h <;> simp [h]
  · rintro (h|h|h)
    · exact ⟨.request,by simp [checks,r,h]⟩
    · exact ⟨.annex,by simp [checks,r,h]⟩
    · exact ⟨.late,by simp [checks,r,h]⟩

theorem accepts (d : Case) (k : (papers d).all (fun a => a.conforms.isSome) = true) :
    verdict d = some true ↔ Required.form d .quoted = some true ∧
      matched d = true ∧ relevant d = true ∧ (∀ r ∈ rows d, Visible d r) ∧
      ∀ p ∈ packets d, Desk.timed d p = some true := by
  rw [positive,clear,Required.unchanged d _ k,asWritten]
  constructor
  · rintro ⟨e,r,m,c,i,v,t⟩
    have a := (matched_iff d).mp m
    exact ⟨⟨e,r,a.1,a.2.2.2.1,c⟩,m,i,v,t⟩
  · rintro ⟨⟨e,r,_,_,c⟩,m,i,v,t⟩
    exact ⟨e,r,m,c,i,v,t⟩




def desk (x : File) : Case :=
  { file := { copy := x.document, face := x.face, linked := (text x).secured,
              request := x.request, stamps := x.stamps, paid := [x.paid],
              start := x.cut, duration := 0, release := none, signs := [] },
    cut := x.cut, closed := .yes, calendar := {}, span := .different, close := 0 }



def single (x : File) :=
  x.request.additions.isEmpty && x.request.main.inventoryKnown && entry (desk x)

theorem single_iff (x : File) : single x = true ↔
    x.request.additions = [] ∧ x.request.main.inventoryKnown = true ∧ entry (desk x) = true := by
  cases h : x.request.additions <;> simp [single,h,List.isEmpty,and_assoc]

theorem packet (x : File) (h : single x = true) :
    resolved (desk x) = true ∧ papers (desk x) = x.request.main.annexes := by
  obtain ⟨a,b,_⟩ := (single_iff x).mp h
  have f : following (desk x) = [] := by
    simp [following,Review.Parcel.part,base,request,desk,a]
  have ex : extra (desk x) = [] := by
    unfold extra
    split <;> simp [f]
  constructor
  · rw [resolved,f]
    simp [main,request,desk,a,b,List.isEmpty]
  · rw [papers,packets,ex]
    simp [List.bind,main,request,desk]

def form (x : File) := Required.form (desk x) .quoted
def judge (x : File) : Check := if single x then verdict (desk x) else none

theorem written_iff (x : File) (h : single x = true) :
    form x = some true ↔ x.request.main.fromParty = (text x).parties.named ∧
    Call.written x.request = true ∧ ∀ ys, Closed x.request.main.annexes ys →
      Call.Bundle.Fits (rule x).required ys := by
  rw [form,Required.written,(packet x h).2,(packet x h).1,((single_iff x).mp h).2.2]
  simp only [true_and]
  rfl

theorem knownForm (x : File) (h : single x = true)
    (k : x.request.main.annexes.all (fun a => a.conforms.isSome) = true) :
    form x = some true ↔ x.request.main.fromParty = (text x).parties.named ∧
      Call.written x.request = true ∧ Call.Bundle.Fits (rule x).required x.request.main.annexes := by
  have z : (papers (desk x)).all (fun a => a.conforms.isSome) = true := by rw [(packet x h).2,k]
  rw [form,Required.unchanged _ _ z,completeForm _ z,(packet x h).2,(packet x h).1,
    ((single_iff x).mp h).2.2]
  simp only [true_and]
  rfl

theorem fixedForm (x : File) (h : single x = true) :
    form x = some true ↔ ∀ ys, Closed x.request.main.annexes ys → form (put x ys) = some true := by
  rw [written_iff x h]
  have a (ys) (q : Closed x.request.main.annexes ys) :
      form (put x ys) = some true ↔ x.request.main.fromParty = (text x).parties.named ∧
      Call.written x.request = true ∧ Call.Bundle.Fits (rule x).required ys :=
    knownForm (put x ys) h (Recourse.Inside.Copy.Inventory.allSettled _ _ q)
  constructor
  · rintro ⟨i,w,f⟩ ys q
    exact (a ys q).mpr ⟨i,w,f ys q⟩
  · intro p
    have t := Call.Bundle.Revision.witness true x.request.main.annexes
    have u := (a _ t).mp (p _ t)
    exact ⟨u.1,u.2.1,fun ys q => ((a ys q).mp (p ys q)).2.2⟩

theorem badPage (x : File) (h : single x = true)
    (bad : ∃ a ∈ x.request.main.annexes, a.conforms = some false) :
    judge x = some false := by
  rw [judge,if_pos h,refuses _ ((single_iff x).mp h).2.2 (packet x h).1]
  obtain ⟨a,m,k⟩ := bad
  rw [← (packet x h).2,← ledger] at m
  obtain ⟨r,i,e⟩ := List.mem_map.mp m
  exact .inr (.inl (.inr ⟨r,i,.inl (by rw [e,k])⟩))



inductive Finding where
  | missing | prohibited | unfit | unresolved | supplied
  deriving DecidableEq, Repr

open Recourse.Inside.Copy (fits)

def diagnose (r : Call.Bundle.Need) (xs : List Call.Annexure) : Finding :=
  match Call.Bundle.Revision.check [r] xs with
  | some true => .supplied
  | none => .unresolved
  | some false =>
    if xs.any (fun a => a.kind == r.kind) then
      if xs.any (fun a => fits a r) then .unfit else .prohibited
    else .missing

theorem diagnosis (r : Call.Bundle.Need) (xs : List Call.Annexure) :
    let no := ∀ ys, Closed xs ys → ¬ Call.Bundle.Fits [r] ys
    let kind := ∃ a ∈ xs, a.kind = r.kind
    let shape := ∃ a ∈ xs, fits a r = true
    (diagnose r xs = .missing ↔ no ∧ ¬ kind) ∧
    (diagnose r xs = .prohibited ↔ no ∧ kind ∧ ¬ shape) ∧
    (diagnose r xs = .unfit ↔ no ∧ kind ∧ shape) ∧
    (diagnose r xs = .supplied ↔ ∀ ys, Closed xs ys → Call.Bundle.Fits [r] ys) ∧
    (diagnose r xs = .unresolved ↔
      (∃ ys, Closed xs ys ∧ Call.Bundle.Fits [r] ys) ∧
      ∃ ys, Closed xs ys ∧ ¬ Call.Bundle.Fits [r] ys) := by
  dsimp only
  rw [← Call.Bundle.Revision.openOnly,← Call.Bundle.Revision.no,← Call.Bundle.Revision.yes]
  have t : (∃ a ∈ xs, a.kind = r.kind) ↔ xs.any (fun a => a.kind == r.kind) = true := by
    simp [List.any_eq_true]
  rw [t,← List.any_eq_true]
  unfold diagnose
  cases Call.Bundle.Revision.check [r] xs with
  | none => simp
  | some b =>
    cases b <;> cases xs.any (fun a => a.kind == r.kind) <;>
      cases xs.any (fun a => fits a r) <;> simp

theorem insufficient (x : File) (h : single x = true)
    (n : Call.Bundle.Revision.check (rule x).required x.request.main.annexes = some false) :
    judge x = some false := by
  rw [judge,if_pos h,refuses _ ((single_iff x).mp h).2.2 (packet x h).1]
  refine .inr (.inl (.inl ?_))
  have w := (Call.Bundle.Revision.no ..).mp n
  rw [covered,(packet x h).2]
  split
  · rename_i k
    have q := Call.Bundle.Revision.old (rule x).required _ k
    rw [fit,(packet x h).2]
    change some (Call.Bundle.covers (rule x).required x.request.main.annexes) = some false
    rw [← q]
    exact n
  · have a := w _ (Call.Bundle.Revision.witness true _)
    have b : Call.Bundle.covers (rule x).required (fill true x.request.main.annexes) = false := by
      rw [← Bool.not_eq_true,Call.Bundle.covers_iff]
      exact a
    change (if Call.Bundle.covers (rule x).required (fill true x.request.main.annexes)
      then none else some false) = some false
    rw [b]; rfl

theorem oneOriginal (x : File) (h : single x = true)
    (who : x.request.main.fromParty = (text x).parties.named)
    (w : Call.written x.request = true) (p : (rule x).required = Call.prescribed.required)
    (tail : List Call.Annexure) (xs : x.request.main.annexes = Call.act :: tail) :
    form x = some true := by
  rw [written_iff x h,xs,p]
  refine ⟨who,w,?_⟩
  intro ys c
  cases c with
  | cons a b t => exact .cons (.front rfl) .nil

end Dogma.Guarantee.PacketVerdict
