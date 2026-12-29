import Dogma.MembersReceipts



set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Secondary.Means.Instant.Presentation.Members.Receipts
open Capital

def posting (a : Company) (e : Entry) :=
  if sameDebt a e && e.what.giver != (principal a).debtor
  then {e with what:={e.what with giver:=(principal a).debtor}} else e
def linked (a : Company) := {a with tape:=a.tape.map (posting a)}

theorem positions (a e) :
    (posting a e).time=e.time ∧ (posting a e).uid=e.uid ∧
    (posting a e).deal=e.deal ∧ (posting a e).what.forKey=e.what.forKey ∧
    (posting a e).what.recipient=e.what.recipient ∧ (posting a e).what.object=e.what.object ∧
    (posting a e).what.units=e.what.units ∧ sameDebt (linked a) (posting a e)=sameDebt a e := by
  unfold posting
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unchanged (a e) (h : sameDebt a e=false ∨ e.what.giver=(principal a).debtor) :
    posting a e=e := by
  rcases h with h|h <;> simp [posting,h]

theorem trace (a d) : seen (linked a) d=(seen a d).map (posting a) := by
  have f (xs : List Entry) :
      ((xs.map (posting a)).filter fun e => e.time.through d.time)=
      (xs.filter fun e => e.time.through d.time).map (posting a) := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,List.filter_cons,(positions a e).1,ih]
      split <;> rfl
  exact f a.tape

theorem history (a d) : rows (linked a) d=(rows a d).map (posting a) := by
  unfold rows
  rw [trace]
  generalize seen a d=xs
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have z := (positions a e).2.2.2.2.2.2.2
    simp only [List.map_cons,List.filter_cons,z,ih]
    split <;> rfl

theorem creditedOnce (a d) : current (linked a) d=current a d := by
  have f (xs : List Entry) : total (xs.map (posting a))=total xs := by
    induction xs with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,total,(positions a e).2.2.2.2.2.2.1,ih]
  simp only [current,history,f]
  rfl

theorem capital (a d t)
    (h : (principal a).deal≠a.charter.issue ∨ (principal a).key≠a.charter.capitalKey) :
    Capital.total a.charter t (seen (linked a) d)=Capital.total a.charter t (seen a d) := by
  have j (e : Entry) : fits a.charter t (posting a e)=fits a.charter t e := by
    cases k : sameDebt a e with
    | false => rw [unchanged _ _ (.inl k)]
    | true =>
      have m : e.deal=(principal a).deal ∧ e.what.forKey=(principal a).key := by
        simpa [sameDebt,principal] using k
      apply Bool.eq_iff_iff.mpr
      rcases h with h|h <;> simp [Capital.proper,Capital.Contribution,(positions a e).2.2.1,(positions a e).2.2.2.1,m.1,m.2,h]
  rw [trace]
  generalize seen a d=xs
  induction xs with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,Capital.total,j,ih,(positions a e).2.2.2.2.2.2.1]

def safe (a : Company) (d : Demand) : Finding → Bool
  | .inside (.assessed z) => !z.allows true || decide (d.what.amount≤(current a d).openAmount)
  | _ => true

def assess (v : OnDate) (law : View) (a : Company) (d : Demand) (xs : List Attribution) :=
  if clear a d xs then (inquire v law (linked a) d).filter (safe a d) else none

theorem answer (v law a d xs u) : assess v law a d xs=some u ↔
    clear a d xs=true ∧ inquire v law (linked a) d=some u ∧ safe a d u=true := by
  cases k : clear a d xs <;> cases i : inquire v law (linked a) d with
  | none => simp [assess,k,i,Option.filter]
  | some q => cases j : safe a d q <;> by_cases w : q=u <;> simp_all [assess,Option.filter]

theorem bounded (v law a d xs z)
    (h : assess v law a d xs=some (.inside (.assessed z))) (p : z.allows true=true) :
    d.what.amount≤a.history.request.what.amount ∧
    d.what.amount+sum (sheet a d)≤(principal a).units ∧
    (∀ e∈rows a d,e.what.giver≠(principal a).debtor →
      e.what.giver∈a.charter.owners ∧ applies xs e d.time=true) := by
  obtain ⟨clearance,i,k⟩ := (answer ..).mp h
  obtain ⟨w,_⟩ := permission _ _ _ _ _ i p
  have bal := (conserved a d).2.1
  simp [safe,p] at k
  refine ⟨w,by omega,?_⟩
  intro e m g
  obtain ⟨own,_,yes⟩ := (((certified ..).mp clearance).2 e m).2.2.2.2.2.resolve_left g
  exact ⟨own,yes⟩

theorem postedByCompany (v law a d xs) (h : clear a d xs=true)
    (p : ∀ e∈a.tape,sameDebt a e=true → e.what.giver=(principal a).debtor) :
    assess v law a d xs=(inquire v law a d).filter (safe a d) := by
  have id (ys : List Entry) (k : ∀ e∈ys,e∈a.tape) : ys.map (posting a)=ys := by
    induction ys with
    | nil => rfl
    | cons e es ih =>
      have m : posting a e=e := by
        cases j : sameDebt a e with
        | true => exact unchanged _ _ (.inr (p e (k _ (.head _)) j))
        | false => exact unchanged _ _ (.inl j)
      rw [List.map_cons,m,ih (fun u g => k u (.tail _ g))]
  have e : linked a=a := by simp [linked,id _ (fun _ g => g)]
  simp [assess,h,e]



def filled (v : OnDate) (a : Company) (d : Demand) (xs : List Attribution) :=
  clear a d xs && ground v (linked a) d==some true &&
    Prefix.ready (packet v (linked a) d) d a.holds &&
    (current a d).openAmount==0

def review (v : OnDate) (law : View) (a : Company) (d : Demand) (xs : List Attribution) :=
  if filled v a d xs then some (Finding.inside (.spent (current a d).extra))
  else assess v law a d xs

theorem exhausted (v a d xs) : filled v a d xs=true ↔
    clear a d xs=true ∧ ground v (linked a) d=some true ∧
    Prefix.Valid (packet v (linked a) d) d a.holds ∧
    (principal a).units≤total (rows a d) := by
  simp [filled,Prefix.complete,current,settle,Nat.sub_eq_zero_iff_le,and_assoc]

theorem spent (v law a d xs) (h : filled v a d xs=true) :
    review v law a d xs=some (.inside (.spent (total (rows a d)-(principal a).units))) ∧
    sum (sheet a d)=(principal a).units ∧ (current a d).openAmount=0 := by
  have k := ((exhausted ..).mp h).2.2.2
  have z : (current a d).openAmount=0 := Nat.sub_eq_zero_of_le k
  have q := (conserved a d).2.1
  simp only [z,Nat.add_zero] at q
  exact ⟨by simp [review,h,current,settle],q,z⟩

theorem proposed (v law a d xs z) :
    review v law a d xs=some (.inside (.assessed z)) ↔
    filled v a d xs=false ∧ clear a d xs=true ∧
    inquire v law (linked a) d=some (.inside (.assessed z)) ∧
    (z.allows true=true → d.what.amount≤(current a d).openAmount) := by
  cases k : filled v a d xs <;> cases l : z.allows true <;>
    simp [review,k,answer,safe,l]

theorem ceiling (v law a d xs z)
    (h : review v law a d xs=some (.inside (.assessed z))) (p : z.allows true=true) :
    d.what.amount≤a.history.request.what.amount ∧
    d.what.amount+sum (sheet a d)≤(principal a).units := by
  have b := ((proposed ..).mp h).1
  rw [review,b] at h
  have e := bounded v law a d xs z h p
  exact ⟨e.1,e.2.1⟩
end Dogma.Secondary.Means.Instant.Presentation.Members.Receipts
