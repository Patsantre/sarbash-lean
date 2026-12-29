import EqBFile
import EqBPermit
import Obligations.Setoff
set_option autoImplicit false
namespace Compare.B
open Life Life.Model Obligations.DebtAssumption
open Obligations.PluralObligation.Recourse (effectiveSetoff)


def counter (t : Terms) (c : Basis) (who key outstanding : Nat) :
    Obligations.ClaimTransfer.Claim Nat Nat Nat :=
  ⟨key,t.creditor,who,c.unit,outstanding,true,.ordinary⟩

def extinguished (left outstanding declared : Nat) : Nat :=
  min left (min outstanding declared)

theorem file_setoff {t : Terms} {c : Basis} {d : Decision} {xs : List Event}
    {s : State t} (file : (dossier t c xs).atTime c.cut c.cut = .ok (s,d))
    {who key : Nat} (member : owes t d who = true) (diff : key ≠ t.debt)
    (outstanding declared : Nat) (acted : Bool) :
    let k := if acted then extinguished s.account.remaining outstanding declared else 0
    (dossier t c xs).setoff who (counter t c who key outstanding) declared acted c.cut c.cut =
      .ok ⟨.ownClaim,s.account.remaining - k,outstanding - k⟩ := by
  unfold File.setoff
  rw [file]
  simp only [bind,Except.bind,pure,Except.pure]
  unfold owes at member
  simp [dossier,agreement,reference,counter,source,diff]
  simp at member
  have h1 : ¬((¬who = t.original ∨ d.mode.owesOriginal = false) ∧
      (who = t.incoming → d.mode.owesIncoming = false)) := by
    rcases member with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]
  have h2 : ¬((¬who = t.original ∨ d.mode.owesOriginal = false) ∧
      (¬who = t.incoming ∨ d.mode.owesIncoming = false)) := by
    rcases member with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]
  simp only [h1,h2,↓reduceIte,false_or]
  cases acted
  · simp
  have eq := account_step s.account (if who = t.incoming ∧ d.mode.owesIncoming then 1 else 0)
    (min outstanding declared)
  simp only [effectiveSetoff] at eq
  simp [effectiveSetoff,eq.1,eq.2.1,extinguished]
  <;> omega

theorem split_setoff (left outstanding declared : Nat) :
    let k := extinguished left outstanding declared
    k ≤ left ∧ k ≤ outstanding ∧ k ≤ declared ∧
    (k = declared ↔ declared ≤ left ∧ declared ≤ outstanding) ∧
    (left - k = 0 ↔ left ≤ outstanding ∧ left ≤ declared) ∧
    left - (left-k) = outstanding - (outstanding-k) := by
  simp only [extinguished]; omega

theorem no_money_snapshot (t : Terms) (c : Basis) (v : Totals) (s : State t)
    {e : Event} {id off debit : Nat} {bar : Bool}
    (fact : e.fact = .remedies id off debit bar) :
    oldStep t c s e = .ok s ∧ entry t c e = none ∧ advance t v e = v := by
  simp [oldStep,entry,advance,effect,fact]


theorem offset_exact {t : Terms} {c : Basis} {e : Event} {w n : Nat}
    (s : State t) (posted : e.fact = .offsetApplied w n) (fit : n ≤ s.account.remaining) :
    ∃ u, oldStep t c s e = .ok u ∧
      u.account.remaining + n = s.account.remaining ∧ u.excess = s.excess ∧
      u.account.received = s.account.received + n ∧
      (effectiveSetoff s.account (seat t w) n).2 = 0 := by
  obtain ⟨_,left,credited,_,unused⟩ := account_step s.account (seat t w) n
  simp only [oldStep,effect,posted]
  refine ⟨_,rfl,?_,rfl,?_,?_⟩
  · simp only [effectiveSetoff,left]; omega
  · simp only [effectiveSetoff,credited,Nat.min_eq_right fit]
  · rw [unused]; omega

theorem available_exact (left outstanding declared : Nat) :
    Obligations.Setoff.availableAmount (some declared) 0
        [⟨0,outstanding⟩] [⟨0,left⟩] = extinguished left outstanding declared := by
  simp [Obligations.Setoff.availableAmount,Obligations.Setoff.portionUnits,Option.elim,extinguished]
  <;> omega

theorem no_service (b : Obligations.Discharge.Book String Nat)
    (n : Obligations.Setoff.Notice Nat) (atDay : Obligations.Surety.Moment)
    (absent : n.delivered = none) :
    (Obligations.Setoff.evaluate b [n] atDay).map Obligations.Setoff.Result.entries = .ok [] :=
  Obligations.Setoff.withoutDelivery b n atDay absent


theorem offset_line {i : Input} {policy : Nat} {a : Answer} (ok : Ready i policy)
    (ev : Model.evaluate i = .ok a) {xs ys : List Event} {e : Event} {w n : Nat}
    (seq : visible i.raw = xs ++ e :: ys) (posted : e.fact = .offsetApplied w n) :
    i.rules.offsetBy ≠ .unverified ∧ n ≠ 0 ∧ n ≤ (totals i.raw.terms xs).left ∧
    ∃ why, why ≠ "" ∧
      (⟨e,(totals i.raw.terms xs).left,.offset w
        (if i.rules.offsetBy = .creditor then i.raw.terms.creditor else w) why⟩ : Ledger.Line)
        ∈ a.book.entries := by
  have permit := ok.payments xs e ys seq
  simp only [Permit,posted] at permit
  obtain ⟨ha,hp,_,_⟩ := evaluated_totals ev
  have money := ((graph _ _).mp ev).money
  rw [ha,hp] at money
  obtain ⟨u,v,run,events,step,suffixRun⟩ :=
    Ledger.split_at_event (xs := xs) (ys := ys) (e := e) money seq
  obtain ⟨why,qualified,ne⟩ := qualify_offset (h := ⟨i.raw.terms,e.day,xs⟩)
    (p := i.rules) (b := u) posted permit.2.2.1 permit.2.2.2
  have paid : u.remaining = (totals i.raw.terms xs).left :=
    congrArg Totals.left (z_total ok.valid.distinct run)
  obtain ⟨_,f,flow,_,rfl⟩ := Ledger.step_ok step
  change Ledger.classify i.raw.terms (qualify i.rules) u e = .ok f at flow
  simp only [Ledger.classify,posted,Ledger.priorHistory,events,qualified,Ledger.classifyOffset,
    bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at flow
  generalize (if i.rules.offsetBy = .creditor then i.raw.terms.creditor else w) = signer at flow ⊢
  repeat' first | contradiction | split at flow
  cases Except.ok.inj flow
  obtain ⟨tail,hist⟩ := (Ledger.run_mono suffixRun).2
  refine ⟨permit.2.2.2,permit.1,permit.2.1,why,ne,?_⟩
  rw [hist,← paid]
  exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ (List.Mem.head _))



theorem terminal_setoff {i : Input} {c : Basis} {d : Decision}
    (z : Ready i c.policy) (pack : FileData i.raw.terms c d)
    {xs : List Event} {e : Event} (seq : visible i.raw = xs ++ [e])
    (win : Window c xs) (no : NoOffset i.raw.terms xs)
    (old : ∀ x ∈ xs, Proper i.raw.terms c x)
    {w n key outstanding declared : Nat} (posted : e.fact = .offsetApplied w n)
    (party : i.rules.offsetBy = .counterparty)
    (member : owes i.raw.terms d w = true) (diff : key ≠ i.raw.terms.debt)
    (matched : n = extinguished (totals i.raw.terms xs).left outstanding declared) :
    ∃ a, Model.evaluate i = .ok a ∧
      (dossier i.raw.terms c xs).setoff w (counter i.raw.terms c w key outstanding)
          declared true c.cut c.cut = .ok ⟨.ownClaim,a.book.remaining,outstanding - n⟩ ∧
      a.book.cost e.id .credited = n ∧ a.book.cost e.id .excess = 0 ∧
      ∃ why, why ≠ "" ∧
        (⟨e,(totals i.raw.terms xs).left,.offset w w why⟩ : Ledger.Line) ∈ a.book.entries := by
  obtain ⟨a,ev⟩ := (ready_success z).2
  have derv := (graph _ _).mp ev
  have v := (Timeline.prepared derv.prepared).valid
  obtain ⟨ha,hp,_,val⟩ := evaluated_totals ev
  rw [ha] at v
  change Timeline.Valid i.raw.terms (visible i.raw) at v
  have neq : xs ≠ [] := by
    intro emp
    have start := (v.atRow xs e [] seq).start.mpr emp
    rw [posted] at start
    contradiction
  obtain ⟨s,run,ho⟩ := file_total pack (v.initial seq neq) win no old
  have amount : s.account.remaining = (totals i.raw.terms xs).left := congrArg Totals.left ho
  rw [seq,totals_next] at val
  have left := congrArg Totals.left val
  simp only [advance,effect,posted,readZ] at left
  have permit := z.payments xs e [] seq
  simp only [Permit,posted] at permit
  have money := derv.money
  rw [ha,hp] at money
  obtain ⟨why,qualified,_⟩ := qualify_offset (h := ⟨i.raw.terms,e.day,xs⟩)
    (p := i.rules) (b := Ledger.Book.initial i.raw.terms) posted permit.2.2.1 permit.2.2.2
  have all (u : Ledger.Book) : qualify i.rules ⟨i.raw.terms,e.day,xs⟩ u e =
      .offset (if i.rules.offsetBy = .creditor then i.raw.terms.creditor else w) why := by
    simp only [qualify,posted] at qualified ⊢
    exact qualified
  have cost := Ledger.offset_once (xs := xs) (ys := []) money seq posted (fun u _ => all u)
  have tagged := (offset_line (xs := xs) (ys := []) z ev seq posted).2.2.2
  rw [party] at tagged
  refine ⟨a,ev,?_,cost.1,cost.2,tagged⟩
  rw [file_setoff run member diff,amount,left,matched]
  rfl

end Compare.B
