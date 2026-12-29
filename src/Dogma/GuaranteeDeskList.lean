import Dogma.GuaranteeDesk



set_option autoImplicit false
namespace Dogma.Guarantee.Desk
open Review (Appearance selected sound)
abbrev Check := Option Bool
def allKnown (xs : List Check) : Check :=
  if some false ∈ xs then some false
  else if xs.all (· == some true) then some true else none
theorem fails (xs) : allKnown xs=some false ↔ some false ∈ xs := by
  unfold allKnown
  split
  · simp_all
  · split <;> simp_all
theorem passes (xs) : allKnown xs=some true ↔ ∀ v ∈ xs, v=some true := by
  unfold allKnown
  split
  · rename_i h
    constructor
    · intro e; cases e
    · intro p; have f := p _ h; cases f
  · simp [List.all_eq_true]

def timed (x : Case) (p : Call.Letter) : Check :=
  match p.filingTime (policy x).deadline (.atMoment ⟨x.cut.day,x.cut.pos⟩) with
  | .ok (.atTime u) => some ((policy x).withinDeadline (doc x).last u)
  | _ => none
def onTime (x : Case) := allKnown ((packets x).map (timed x))
theorem timely (x) : onTime x=some true ↔ ∀ p ∈ packets x, timed x p=some true := by
  simp [onTime,passes]
theorem delay (x) : onTime x=some false ↔ ∃ p ∈ packets x, timed x p=some false := by
  simp [onTime,fails]
theorem filed (x p u)
    (h : p ∈ packets x)
    (d : p.filingTime (policy x).deadline (.atMoment ⟨x.cut.day,x.cut.pos⟩)=.ok (.atTime u))
    (t : onTime x=some true) : Call.By (policy x) (doc x).last u := by
  have v := (timely x).mp t p h
  simpa [timed,d,Call.by_iff] using v

structure Row where
  page : Call.Annexure
  sent : Nat
  slot : Nat
def number (freq : Key → Nat) : List (Call.Annexure × Nat) → List Row
  | [] => []
  | (a,d)::rest => ⟨a,d,freq a.kind⟩ ::
    number (fun k => if k=a.kind then freq k + 1 else freq k) rest
def rows (x : Case) := number (fun _ => 0)
  ((packets x).bind fun p => p.annexes.map (fun a => (a,p.sent.day)))
theorem leaves (freq : Key → Nat) (xs : List (Call.Annexure × Nat)) :
    (number freq xs).map (·.page)=xs.map Prod.fst := by
  induction xs generalizing freq with
  | nil => rfl
  | cons e xs ih => cases e; simp [number,ih]
theorem ledger (x) : (rows x).map (·.page)=papers x := by
  unfold rows papers
  rw [leaves]
  generalize packets x = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.bind,List.map_append,List.map_map,Function.comp_def] at ih ⊢; exact ih

def same (r : Row) (a : Appearance) := r.page.kind==a.exhibit && r.slot==a.slot
def visible (x : Case) := (x.file.stamps.filter (selected .demand (request x))).map
  (fun a => {a with actual:=none})
def relevant (x : Case) := (visible x).all fun a => (rows x).any (fun r => same r a)
def matchesRow (x : Case) (r : Row) := (visible x).filter (same r)
def face (x : Case) (r : Row) : Check :=
  match matchesRow x r with
  | [a] => if a.dated≤r.sent then some (sound x.file.copy.sent.since a) else none
  | _ => none
def observed (x : Case) (r : Row) := allKnown [r.page.conforms,face x r]
def covered (x : Case) : Check :=
  if (papers x).all (fun a => a.conforms.isSome) then some (fit x)
  else if Call.Bundle.covers (policy x).required
    ((papers x).map (fun a => {a with conforms:=some (a.conforms.getD true)})) then none else some false
def audit (x : Case) : Check :=
  allKnown (covered x :: (if relevant x then some true else none) :: (rows x).map (observed x))
def Visible (x : Case) (r : Row) :=
  r.page.conforms=some true ∧ ∃ a, matchesRow x r=[a] ∧ a.dated≤r.sent ∧
    a.form=true ∧ a.contents=true ∧ a.particulars=true ∧
    (∀ n, x.file.copy.sent.since=some n → n≤a.dated)
theorem inspect_iff (x r) : observed x r=some true ↔ Visible x r := by
  simp only [observed,passes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Visible]
  unfold face
  cases e : matchesRow x r with
  | nil => simp
  | cons a as =>
    cases as with
    | cons => simp
    | nil =>
      cases x.file.copy.sent.since <;> simp [sound,and_assoc]
theorem audited (x : Case) : audit x=some true ↔
    covered x=some true ∧ relevant x=true ∧ ∀ r ∈ rows x, Visible x r := by
  cases h : relevant x <;> simp [audit,passes,h,inspect_iff]
theorem numbered (x r) (u : audit x=some true) (h : r ∈ rows x) :
    ∃ a ∈ visible x, r.page.kind=a.exhibit ∧ r.slot=a.slot ∧ a.dated≤r.sent ∧
      ∀ b ∈ visible x, same r b=true → b=a := by
  obtain ⟨_,a,e,d,_⟩ := (audited x).mp u |>.2.2 r h
  have ha : a ∈ matchesRow x r := by simp [e]
  obtain ⟨v,g⟩ := List.mem_filter.mp ha
  obtain ⟨p,q⟩ := (show r.page.kind=a.exhibit ∧ r.slot=a.slot from by simpa [same] using g)
  refine ⟨a,v,p,q,d,?_⟩
  intro b z w
  have hb : b ∈ matchesRow x r := List.mem_filter.mpr ⟨z,w⟩
  simpa [e] using hb
end Dogma.Guarantee.Desk
