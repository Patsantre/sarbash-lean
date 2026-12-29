import Dogma.NegotiationInterestCriteria




set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse
open Interest (Entered)



inductive Fragment where
  | notCalledUnlawful
  | noExpressBan
  | noPenaltyForPreparation
  | authorTherefore
  deriving DecidableEq, Repr

def page17 : List Fragment :=
  [.notCalledUnlawful,.noExpressBan,.noPenaltyForPreparation,.authorTherefore]

def intact (xs : List Fragment) : Bool := page17.all fun f => decide (f ∈ xs)

theorem intact_iff (xs : List Fragment) :
    intact xs = true ↔
      Fragment.notCalledUnlawful ∈ xs ∧ Fragment.noExpressBan ∈ xs ∧
      Fragment.noPenaltyForPreparation ∈ xs ∧ Fragment.authorTherefore ∈ xs := by
  simp [intact,page17,List.all_eq_true,and_assoc]

theorem missing (f : Fragment) :
    intact (page17.filter (fun t => t != f)) = false := by
  cases f <;> decide





structure Comment where
  formalArgument : Bool
  intendedLure : Bool
  againstWriter : Bool
  possibleReproach : Bool
  deriving DecidableEq, Repr

def comment (xs : List Fragment) (x : Input) (a : Answer) : Comment :=
  ⟨intact xs && a.result.accepted.signature && x.file.clause.ambiguous,
   a.draft.trap && planned x, a.result.accepted.against, a.result.reproach⟩





structure Attributed (xs : List Fragment) (x : Input) (s : Bool) (a : Answer)
    (c : Comment) : Prop where
  formal : c.formalArgument = true ↔ (∀ f ∈ page17, f ∈ xs) ∧
    (a.recognized = true ∧ Entered x.file) ∧ x.file.clause.ambiguous = true
  lure : c.intendedLure = true ↔ x.file.clause.ambiguous = true ∧
    a.hidden = true ∧ Aim.profitByReading ∈ x.aims
  response : c.againstWriter = true ↔ (a.recognized = true ∧ Entered x.file) ∧
    x.file.clause.ambiguous = true ∧ (s = true → a.hidden = true)
  reproach : c.possibleReproach = true ↔ Personal x a.recognized ∧
    x.file.clause.ambiguous = true ∧ (s = true → a.hidden = true)

theorem comment_iff (xs : List Fragment) {x : Input} {s : Bool} {a : Answer}
    (w : Possible x s a) (c : Comment) :
    comment xs x a = c ↔ Attributed xs x s a c := by
  obtain ⟨_,_,_,d,e,r⟩ := (facts_iff ..).mp w
  have t : Attributed xs x s a (comment xs x a) := by
    refine ⟨?_,?_,e.against,r⟩
    · simp only [comment,Bool.and_eq_true,intact,List.all_eq_true,decide_eq_true_eq,
        e.signature,and_assoc]
    · simp only [comment,Bool.and_eq_true,d.trap,planned,decide_eq_true_eq,and_assoc]
  constructor
  · rintro rfl
    exact t
  · intro u
    have hf := Bool.eq_iff_iff.mpr (t.formal.trans u.formal.symm)
    have hl := Bool.eq_iff_iff.mpr (t.lure.trans u.lure.symm)
    have hw := Bool.eq_iff_iff.mpr (t.response.trans u.response.symm)
    have hr := Bool.eq_iff_iff.mpr (t.reproach.trans u.reproach.symm)
    cases c
    simp only [comment, Comment.mk.injEq]
    exact ⟨hf,hl,hw,hr⟩



structure Record where
  choice : Answer
  permission : Evidence
  expected : Bool
  received : Option (Person × Nat)
  allocatedToWriter : Nat
  author : Comment
  deriving DecidableEq, Repr

def report (x : Input) (s : Bool) : Option (List Record) :=
  (evaluate x s).map fun rs => rs.map fun a =>
    ⟨a,x.permitted,planned x,receipt x,x.price.extra x.file.c.left,comment page17 x a⟩

theorem report_iff (x : Input) (s : Bool) (r : Record) :
    (∃ rs, report x s = some rs ∧ r ∈ rs) ↔
      Possible x s r.choice ∧ r.permission = x.permitted ∧
      (r.expected = true ↔ Aim.profitByReading ∈ x.aims) ∧ r.received = receipt x ∧
      r.allocatedToWriter = x.price.extra x.file.c.left ∧
      Attributed page17 x s r.choice r.author := by
  constructor
  · rintro ⟨rs,eq,m⟩
    cases ev : evaluate x s with
    | none => simp [report,ev] at eq
    | some rows =>
      simp only [report,ev,Option.map,Option.some.injEq] at eq
      subst rs
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      have w : Possible x s a := ⟨rows,ev,ha⟩
      exact ⟨w,rfl,by simp [planned],rfl,rfl,(comment_iff page17 w _).mp rfl⟩
  · rintro ⟨w,pr,pl,rc,ex,att⟩
    have ca := (comment_iff page17 w _).mpr att
    have ep : planned x = r.expected :=
      Bool.eq_iff_iff.mpr (by rw [pl,planned,decide_eq_true_eq])
    obtain ⟨rows,ev,m⟩ := w
    unfold report
    rw [ev,Option.map]
    refine ⟨_,rfl,List.mem_map.mpr ⟨_,m,?_⟩⟩
    rw [← pr,ep,← rc,← ex,ca]



theorem independent (x : Input) (s : Bool) (e : Evidence) (gs : List Aim)
    (t : Option (Item Delivery)) :
    evaluate {x with permitted := e, aims := gs, payment := t} s = evaluate x s := rfl





structure External where
  calledUnlawful : Bool
  expressBan : Bool
  preparationPenalty : Bool
  lawful : Bool
  otherConsequence : Bool
  otherSanction : Bool
  deriving DecidableEq, Repr

def Silence (z : External) : Prop := z.calledUnlawful = false ∧ z.expressBan = false



theorem silence_alone (penalty : Bool) :
    ∃ z, Silence z ∧ z.preparationPenalty = penalty :=
  ⟨⟨false,false,penalty,false,false,false⟩,⟨rfl,rfl⟩,rfl⟩

def Concedes (x : Input) (z : External) : Prop :=
  Silence z ∧ z.preparationPenalty = false ∧ x.permitted.allows z.lawful = true

theorem boundary_iff (x : Input) (s : Bool) (a : Answer) (l c p : Bool) :
    (∃ z, Possible x s a ∧ (comment page17 x a).formalArgument = true ∧
      Concedes x z ∧ z.lawful = l ∧ z.otherConsequence = c ∧ z.otherSanction = p) ↔
    Possible x s a ∧ a.recognized = true ∧ Entered x.file ∧
      x.file.clause.ambiguous = true ∧ x.permitted.allows l = true := by
  constructor
  · rintro ⟨z,w,full,⟨_,_,law⟩,rfl,_,_⟩
    obtain ⟨_,⟨hk,en⟩,am⟩ := ((comment_iff page17 w _).mp rfl).formal.mp full
    exact ⟨w,hk,en,am,law⟩
  · rintro ⟨w,hk,en,am,law⟩
    exact ⟨⟨false,false,false,l,c,p⟩,w,((comment_iff page17 w _).mp rfl).formal.mpr
      ⟨fun _ m => m,⟨hk,en⟩,am⟩,⟨⟨rfl,rfl⟩,rfl,law⟩,rfl,rfl,rfl⟩

end Dogma.Faith.Negotiations.PriceUse
