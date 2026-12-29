import Dogma.PaperSources
set_option autoImplicit false

namespace Dogma.Personal.Papers.Listing.Sources
open Transfer Exceptions
open Transfer.Collateral (Case)



def succeeds (a : Acts) (b : Case) :=
  if bound b.payment b.claim b.paid && retain a b .title == some true then
    result b.payment b.cut else none

def Right (a : Acts) (b : Case) (z : Result) :=
  bound b.payment b.claim b.paid = true ∧ Regular a b .title true ∧
  Law b.payment b.cut ∧ made b.payment = z

theorem succeeds_iff (a b z) : succeeds a b = some z ↔ Right a b z := by
  unfold succeeds
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,retain_iff] at h
    simp only [Right,title,h.1,h.2,true_and]
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,retain_iff] at h
    exact ⟨(fun t => by cases t),fun t => (h ⟨t.1,t.2.1⟩).elim⟩

def resolve (a : Acts) (b : Case) (z : Result) (v : Viewpoint) (f : File) (es : List Visit) :=
  match retain a b .documents with
  | none => Status.openFacts
  | some false => .changed
  | some true =>
    if valid b v f es then .remaining (rest b z v f es b.cut) else .openFacts

def report (a : Acts) (b : Case) (v : Viewpoint) (f : File) (es : List Visit) :=
  (succeeds a b).map fun z => (z,resolve a b z v f es)

def Documents (a : Acts) (b : Case) (z : Result) (v : Viewpoint) (f : File)
    (es : List Visit) : Status → Prop
  | .changed => Regular a b .documents false
  | .remaining ps => Regular a b .documents true ∧ valid b v f es = true ∧
      rest b z v f es b.cut = ps
  | .openFacts => ¬Regular a b .documents false ∧
      ¬ (Regular a b .documents true ∧ valid b v f es = true)

theorem exact (a b v f es z s) : report a b v f es = some (z,s) ↔
    Right a b z ∧ Documents a b z v f es s := by
  have pair : report a b v f es = some (z,s) ↔
      succeeds a b = some z ∧ resolve a b z v f es = s := by
    simp [report]
    exact ⟨fun ⟨_,e,rfl,t⟩ => ⟨e,t⟩,fun ⟨e,t⟩ => ⟨z,e,rfl,t⟩⟩
  rw [pair,succeeds_iff]
  apply and_congr_right
  intro _
  cases k : retain a b .documents with
  | none => cases s <;> simp [Documents,resolve,← retain_iff,k]
  | some t =>
    cases t <;> cases h : valid b v f es <;> cases s <;>
      simp [Documents,resolve,← retain_iff,k,h]

theorem oldReport (b v f es) :
    report (oldRange b.reading) b v f es = dossier b v f es := by
  simp only [report,succeeds,resolve,oldDecision,dossier,evaluate,Collateral.titleOf,
    convey,Collateral.clause]
  rfl

theorem pending (a b v f es z ps p) (ok : report a b v f es = some (z,.remaining ps)) :
    p ∈ ps ↔ p ∈ f.papers ∧ relevant v p.testifies = true ∧
      ¬∃ e ∈ es, e.time.through b.cut = true ∧ e.deal = b.payment.primary.b.deal ∧ proper b z p e := by
  rw [← ((exact ..).mp ok).2.2.2]
  exact missing ..



theorem fixedSides (a b v f es z s)
    (ok : report a b v f es = some (z,s)) (q : Issue) (other : Acts)
    (absent : ∀ x ∈ b.clauses, x.source ≠ .otherAct) :
    retain a b q = retain other b q ∧ report other b v f es = some (z,s) := by
  have same (q x) (m : x ∈ b.clauses) : inScope a b q x = inScope other b q x := by
    have ne := absent x m
    unfold inScope
    cases e : x.source <;> first | rfl | exact (ne e).elim
  have holds (i) : retain a b i = retain other b i := by
    have equiv (x : Clause → Bool) :
        (b.clauses.any (fun u => inScope a b i u && x u)) =
        (b.clauses.any (fun u => inScope other b i u && x u)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨u,m,p⟩ => ⟨u,m,by rw [← same i u m]; exact p⟩,
        fun ⟨u,m,p⟩ => ⟨u,m,by rw [same i u m]; exact p⟩⟩
    simp only [retain,active,openQuestion,Bool.and_assoc,equiv]
  exact ⟨holds q,by simpa only [report,succeeds,resolve,holds] using ok⟩

end Dogma.Personal.Papers.Listing.Sources
