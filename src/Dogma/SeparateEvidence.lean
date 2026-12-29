import Dogma.SeparateActs
import Dogma.ExtraSourceReview




set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
open Offset Several
open Several.ExtraSource (Sheet sites applySheet original Prepared Settled)

structure Study where
  acts : SeparateActs.Input
  together : Sheet → Bool := fun _ => true

def Study.evidence (i : Study) : ExtraSource.Input := ⟨i.acts.file,i.together,none⟩
def sheets (i : Study) := ExtraSource.sheets i.evidence
def Fits (i : Study) (q : Sheet) := ExtraSource.Compatible i.evidence q
def atSheet (i : Study) (q : Sheet) := {i.acts with file:=applySheet i.acts.file q}

theorem sheets_iff (i q) : q ∈ sheets i ↔ Fits i q := ExtraSource.sheets_iff ..

theorem unchangedData (i q) :
    (atSheet i q).file.inventory.posted = i.acts.file.inventory.posted ∧
    (atSheet i q).file.demand=i.acts.file.demand ∧
    (atSheet i q).clause=i.acts.clause ∧ (atSheet i q).opening=i.acts.opening ∧
    (atSheet i q).funding=i.acts.funding := ⟨rfl,rfl,rfl,rfl,rfl⟩

def table (v : Means.Reading) (i : Study) :=
  (sheets i).map fun q => (q,run v (atSheet i q))

theorem table_iff (v i q w) :
    (q,w) ∈ table v i ↔ Fits i q ∧ run v (atSheet i q)=w := by
  simp [table,List.mem_map,sheets_iff]
  exact ⟨fun ⟨_,p,e,g⟩ => e ▸ And.intro p g,fun ⟨p,g⟩ => ⟨q,p,rfl,g⟩⟩

def Branch (i : Study) (q : Sheet) (n : Nat) (s : Register.Ledger) :=
  Fits i q ∧ Basis (atSheet i q) n s

theorem row_iff (v i q r) :
    (q,some r) ∈ table v i ↔
      ∃ n s, Branch i q n s ∧ report v (atSheet i q) n s = r := by
  rw [table_iff,run_iff]
  exact ⟨fun ⟨p,n,s,k,e⟩ => ⟨n,s,⟨p,k⟩,e⟩,fun ⟨n,s,⟨p,k⟩,e⟩ => ⟨p,n,s,k,e⟩⟩

def covered (v : Means.Reading) (i : Study) :=
  ExtraSource.ready i.acts.file && (table v i).all fun p => p.2.isSome

def Complete (i : Study) :=
  Prepared i.acts.file ∧ ∀ q, Fits i q → ∃ n s, Basis (atSheet i q) n s

theorem covered_iff (v i) : covered v i=true ↔ Complete i := by
  rw [covered,Bool.and_eq_true,ExtraSource.ready_iff,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h q m
    have a := h _ ((table_iff v i q _).mpr ⟨m,rfl⟩)
    change (run v (atSheet i q)).isSome=true at a
    cases k : run v (atSheet i q) with
    | none => rw [k] at a; contradiction
    | some r =>
      obtain ⟨n,s,b,_⟩ := (run_iff ..).mp k
      exact ⟨n,s,b⟩
  · rintro h ⟨q,w⟩ a
    obtain ⟨p,rfl⟩ := (table_iff ..).mp a
    obtain ⟨n,s,b⟩ := h q p
    have l := (run_iff v _ _).mpr ⟨n,s,b,rfl⟩
    simp [l]

theorem gap (v i) : covered v i=false ↔
    ¬Prepared i.acts.file ∨ ∃ q, (q,none) ∈ table v i := by
  constructor
  · intro h
    by_cases p : Prepared i.acts.file
    · right
      apply Classical.byContradiction
      intro n
      have u : covered v i=true := by
        rw [covered,Bool.and_eq_true,ExtraSource.ready_iff,List.all_eq_true]
        refine ⟨p,?_⟩
        rintro ⟨q,_|x⟩ w
        · exact False.elim (n ⟨q,w⟩)
        rfl
      rw [h] at u
      contradiction
    exact .inl p
  · intro n
    cases e : covered v i with
    | false => rfl
    | true =>
      rw [covered,Bool.and_eq_true,ExtraSource.ready_iff,List.all_eq_true] at e
      rcases n with l|⟨q,w⟩
      · exact False.elim (l e.1)
      have j := e.2 _ w
      contradiction

def outcomes (v : Means.Reading) (i : Study) :=
  (table v i).bind fun x => x.2.toList

theorem outcomes_iff (v i r) :
    r ∈ outcomes v i ↔ ∃ q n s, Branch i q n s ∧ report v (atSheet i q) n s = r := by
  simp only [outcomes,Joint.collect,←row_iff]
  constructor
  · rintro ⟨⟨q,r₀⟩,h,l⟩
    cases r₀ <;> simp at l
    subst r
    exact ⟨q,h⟩
  · rintro ⟨q,h⟩
    exact ⟨_,h,by simp⟩

end Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
