import EqDStory
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 900000

theorem entitlementBound {t : Terms} {b : Book} {l : Line} {p : Path} {d m : Nat}
    (award : entitlement t b l p = .ok (d,m)) (pool : p.pool = .credited) :
    m ≤ l.credited := by
  cases p <;> try contradiction
  all_goals
    simp only [entitlement,Path.pool,pure,Except.pure,bind,Except.bind,throw,throwThe,
      MonadExceptOf.throw,↓reduceIte] at award
    repeat' first | contradiction | split at award
    all_goals cases Except.ok.inj award
    all_goals first
    | exact Nat.le_refl _
    | exact Nat.sub_le _ _
    | exact Nat.le_of_not_gt (by assumption)
    | (rename_i splitShares _
       have s := shares_exact splitShares
       simp only [Money] at *
       omega)

theorem findSource {b : Book} {id : Nat} {l : Line}
    (hit : b.lookup id = some l) : l ∈ b.entries ∧ l.event.id = id := by
  unfold Book.lookup at hit
  generalize b.entries = rows at hit ⊢
  induction rows with
  | nil => contradiction
  | cons y rows ih =>
    rw [List.find?] at hit
    split at hit
    · rename_i found
      cases Option.some.inj hit
      exact ⟨List.mem_cons_self ..,by simpa using found⟩
    obtain ⟨mem,key⟩ := ih hit
    exact ⟨List.mem_cons_of_mem _ mem,key⟩

theorem backed {a : Answer} {id : Nat} {p : Path} {c : Claim}
    (ok : a.review id p = .ok c) (pool : p.pool = .credited) :
    ∃ l, a.book.lookup id = some l ∧ l ∈ a.book.entries ∧ l.event.id = id ∧
      l.bearer = some c.holder ∧ c.limit ≤ l.credited ∧ c.due + c.recovered = c.limit ∧
      c.path = p ∧ c.source = id := by
  have raw := (bare ok).1
  obtain ⟨src,path,_,eq,_⟩ := review_sound raw
  simp only [Ledger.review,pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at raw
  split at raw
  · rename_i l look
    split at raw
    · rename_i holder own
      split at raw
      · contradiction
      rename_i v ent
      obtain ⟨d,m⟩ := v
      repeat' first | contradiction | split at raw
      cases Except.ok.inj raw
      exact ⟨l,look,(findSource look).1,(findSource look).2,own,entitlementBound ent pool,eq,path,src⟩
    contradiction
  contradiction

theorem linked {i : Input} {a : Answer} {id : Nat} {p : Path} {c : Claim}
    (ok : Model.evaluate i = .ok a) (r : a.review id p = .ok c) (pool : p.pool = .credited) :
    a.book.remaining + c.due + c.recovered ≤ i.raw.terms.principal ∧
    ∀ f, a.review id .refund = .ok f →
      ∃ l, a.book.lookup id = some l ∧ c.limit + f.limit ≤ l.received ∧ f.recovered = 0 := by
  obtain ⟨l,hit,mem,_,_,le,eq,_⟩ := backed r pool
  have bal := (accounting ok mem).1
  have sub : l.credited ≤ a.book.credited := by
    obtain ⟨x,y,h⟩ := locate_line mem
    simp only [Book.credited,h,total_append,total,Money]; omega
  constructor
  · simp only [Money] at *
    omega
  intro f issued
  obtain ⟨line,h,_,_,_,limit,nothing,_⟩ := refundOnly ok issued
  cases Option.some.inj (h.symm.trans hit)
  exact ⟨_,hit,by rw [limit,← (line_bounds _).2.1]; exact Nat.add_le_add_right le _,nothing⟩

open Obligations.PluralObligation


def Totals {n : Nat} (a : Recourse.External 2 n) :=
  a.remaining + a.attributed 0 + a.attributed 1 = n

theorem totalsStep {n : Nat} (a : Recourse.External 2 n) (h : Totals a)
    (j : Fin 2) (x : Nat) : Totals (a.post j x) := by
  have net := a.conserved j x
  have zero : (a.post j x).attributed 0 = (if j = 0 then a.creditable j x else 0) + a.attributed 0 := by
    by_cases z : j = 0 <;> simp [Account.attributed,Account.post,z]
  have one : (a.post j x).attributed 1 = (if j = 1 then a.creditable j x else 0) + a.attributed 1 := by
    by_cases z : j = 1 <;> simp [Account.attributed,Account.post,z]
  unfold Totals at *
  rw [zero,one]
  have h2 : j = 0 ∨ j = 1 := by omega
  rcases h2 with rfl | rfl <;> simp <;> omega

def personal (n : Nat) (xs : List (Fin 2 × Nat)) : Recourse.External 2 n :=
  xs.foldl (fun a y => a.post y.1 y.2) (.start _)

theorem noOpposedRegress (n : Nat) (xs : List (Fin 2 × Nat)) (s : Division 2 n) :
    let a := personal n xs
    Totals a ∧ (Recourse.initialExcess a s 0 = 0 ∨ Recourse.initialExcess a s 1 = 0) ∧
    a.remaining + Recourse.initialExcess a s 0 + Recourse.initialExcess a s 1 ≤ n := by
  have inv (a : Recourse.External 2 n) (start : Totals a) :
      Totals (xs.foldl (fun b y => b.post y.1 y.2) a) := by
    induction xs generalizing a with
    | nil => exact start
    | cons y _ ih => exact ih _ (totalsStep a start _ _)
  have live : Totals (personal n xs) := inv (.start _) (by
    simp [Totals,Account.remaining,Account.start,Account.received,Account.attributed])
  have shares : s.amount 0 + (s.amount 1 + 0) = n := s.covers
  refine ⟨live,?_⟩
  unfold Totals at live
  simp only [Recourse.initialExcess]
  constructor <;> omega

end Compare.D
