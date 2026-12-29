import Dogma.UnilateralGroup
set_option autoImplicit false
namespace Dogma.Unilateral.Group

theorem allBusiness (w v q m g)
    (h : ∀ p∈members q m, asBusiness v p=true) :
    g∈rights w v q m ↔ ∃ r∈q.lawsAndTerms, Applies q r ∧ r.ground=g := by
  have agree : Mandate w v q m := Or.inl h
  simp [power,Entitled,agree]

theorem mixed (w v q m)
    (b : ∃ p∈members q m, asBusiness v p=true)
    (n : ∃ p∈members q m, asBusiness v p=false) :
    .agreement ∈ rights w v q m ↔
      (∃ r∈q.lawsAndTerms, Applies q r ∧ r.ground=.agreement) ∧
      (asBusiness v q.c.first=false ∨ Exception w q) := by
  have no : ¬∀ p∈members q m, asBusiness v p=true := by
    obtain ⟨p,u,t⟩ := n
    intro e; rw [e p u] at t; contradiction
  have branch (d : asBusiness v q.c.first=false) :
      ∃ p∈others q m, asBusiness v p=true := by
    obtain ⟨p,h,k⟩ := b
    rcases List.mem_cons.mp h with rfl|l
    · rw [d] at k;contradiction
    exact ⟨_,l,k⟩
  have u : Mandate w v q m ↔ asBusiness v q.c.first=false ∨ Exception w q := by
    cases a : asBusiness v q.c.first
    · simp [Mandate,a,branch a]
    · simp [Mandate,a,no]
  simp only [power,Entitled,u,ne_eq,not_true_eq_false,false_or]
  exact ⟨fun ⟨r,h,k,o,z⟩ => ⟨⟨r,h,k,o⟩,z⟩,fun ⟨⟨r,h,k,o⟩,z⟩ => ⟨r,h,k,o,z⟩⟩

theorem byAct (w v q m g) (law : g≠Ground.agreement) :
    g∈rights w v q m ↔ ∃ r∈q.lawsAndTerms, Applies q r ∧ r.ground=g := by
  simp [power,Entitled,law]

theorem bar (w v q m)
    (well : Many.Distinct ((members q m).map Party.id))
    (no : ∀ r∈q.lawsAndTerms, Applies q r → r.ground=.agreement ∧ ¬Mandate w v q m) :
    read w v q (some m)=some [] := by
  refine (negative ..).mpr ⟨well,?_⟩
  rintro ⟨_,r,h,j,rfl,k⟩
  obtain ⟨u,a⟩ := no r h j
  exact a (k.resolve_left (fun z => z u))

namespace Tests
def third (b : Bool) : Option (List Party) := some [⟨30,true,b⟩]
def noneGiven (a : Act) : Question := ⟨ordinary true true,a,[],[],false⟩
def allFour (a : Act) : Question :=
  {noneGiven a with lawsAndTerms:=[⟨7,10,a,.code⟩,⟨7,10,a,.statute⟩,
    ⟨7,10,a,.regulation⟩,⟨7,10,a,.agreement⟩]}
def test (q : Question) (b : Bool) := read .quote .notAll q (third b)

theorem base :
    test (noneGiven .leave) true=some [] ∧ test (noneGiven .alter) false=some [] ∧
    test {variation with act:=.leave} true=some [] ∧ test {lease with act:=.alter} true=some [] ∧
    test {lease with lawsAndTerms:=[⟨7,30,.leave,.code⟩,⟨8,10,.leave,.statute⟩]} true=some [] ∧
    test (allFour .leave) true=some [.code,.statute,.regulation,.agreement] ∧
    test (allFour .alter) true=some [.code,.statute,.regulation,.agreement] ∧
    test (allFour .alter) false=some [.code,.statute,.regulation] ∧
    test variation false=some [] ∧
    read .quote .status variation (third false)=some [.agreement] ∧
    read .quote .notAll variation none=none ∧
    read .quote .notAll variation (some [⟨20,true,false⟩])=none := by decide

def withPermission := {lease with special:=[rule .regulation]}
def privateParty := contract false false true false

theorem voices :
    test withPermission false=some [.agreement] ∧
    read .strictLaw .notAll withPermission (third false)=some [] ∧
    test {withPermission with lawsAndTerms:=[]} false=some [] ∧
    test {withPermission with special:=[⟨7,10,.alter,.statute⟩]} false=some [] ∧
    test {withPermission with special:=[rule .agreement]} false=some [] ∧
    read .strictLaw .notAll {withPermission with special:=[rule .statute]}
      (third false)=some [.agreement] ∧
    read .quote .mixedOnly privateParty (third true)=some [.agreement] ∧
    read .quote .mixedOnly privateParty (third false)=some [] ∧
    test privateParty false=some [.agreement] ∧
    read .quote .mixedOnly {privateParty with lawsAndTerms:=[rule .code,rule .agreement]}
      (third false)=some [.code] := by decide
end Tests
end Dogma.Unilateral.Group
