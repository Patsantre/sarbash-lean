import Dogma.SeparateEvidenceAnswer
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
open Offset Several
open Several.ExtraSource (Sheet sites applySheet original Prepared Settled)

theorem closedData {j n s} (h : Basis j n s) : Settled j.file := by
  intro w m
  have a := h.verified.roster.filed w m
  cases w with
  | bank => exact a.2
  | net =>
    obtain ⟨_,_,p,_,_,_,_,x,y,z⟩ := a
    exact ⟨p,x,y,z⟩

theorem settled (v : Means.Reading) (i : Study) (r : Outcome)
    (k : i.together (original (sites i.acts.file))=true) (ok : run v i.acts=some r) :
    table v i=[(original (sites i.acts.file),some r)] ∧ outcomes v i=[r] ∧
    (∀ z,possible v i z=some (r.limits.allows z)) ∧ ask v i=examine v i.acts := by
  obtain ⟨n,s,h,_⟩ := (run_iff ..).mp ok
  have p := ExtraSource.ofVerified h.verified
  have ready := (ExtraSource.ready_iff ..).mpr p
  have e : sheets i = [original (sites i.acts.file)] :=
    ExtraSource.fixedSheets i.evidence p (closedData h) k
  have atQ : atSheet i (original (sites i.acts.file))=i.acts := by
    simp [atSheet,ExtraSource.unchanged]
  have row : table v i=[(original (sites i.acts.file),some r)] := by
    simp [table,e,atQ,ok]
  have out : outcomes v i=[r] := by simp [outcomes,row,List.bind,List.join]
  have c : covered v i=true := by simp [covered,ready,row]
  exact ⟨row,out,by simp [possible,c,out],by simp [ask,c,out,examine,ok,List.bind,List.join]⟩

theorem connected {v} {i : Study} {q r} (p : Prepared i.acts.file)
    (h : (q,some r) ∈ table v i) :
    (∀ w ∈ i.acts.file.roster, ExtraSource.ReadsBack w (ExtraSource.pick q w)) ∧
    r.left + (r.cash+r.net)=i.acts.file.main.b.units ∧ r.available ≤ r.left ∧
    (∃ z, r.limits.allows z=true) ∧
    ∀ z, r.limits.allows z=true → z ≤ r.left ∧ z ≤ r.gate ∧ z ≤ i.acts.file.docket.relation.bound := by
  obtain ⟨c,b⟩ := (table_iff ..).mp h
  have l : (atSheet i q).file.main=i.acts.file.main :=
    (ExtraSource.roster_eq (i:=i.evidence) (xs:=q) p c).2
  have t := intact v (atSheet i q) r b
  rw [l] at t
  exact ⟨ExtraSource.sameChoice (i:=i.evidence) (xs:=q) p c,t⟩

theorem ledger (v : Means.Reading) (i : Study) (q : Sheet)
    (cash net left n m z : Nat) :
    (∃ r, (q,some r) ∈ table v i ∧ r.cash=cash ∧ r.net=net ∧ r.left=left ∧
      r.gate=n ∧ r.available=m ∧ r.limits.allows z=true) ↔
    let j := atSheet i q
    ∃ s, Branch i q n s ∧ s.money j.file.main.b.key=cash ∧ s.offset j.file.main.b.key=net ∧
      left+(cash+net)=j.file.main.b.units ∧ Plan j s m ∧ (∀ l, Plan j s l → l ≤ m) ∧
      ∃ x, Remaining j.file n s x ∧ min j.file.docket.relation.bound (access v x m)=z := by
  let j := atSheet i q
  constructor
  · rintro ⟨r,p,a,b,c,d,u,l⟩
    obtain ⟨n',s,t,rfl⟩ := (row_iff ..).mp p
    obtain ⟨x,h,g⟩ := (limits_iff v t.2 _).mp l
    change n'=n at d
    subst n'
    change maximum j s=m at u
    change s.money j.file.main.b.key=cash at a
    change s.offset j.file.main.b.key=net at b
    change Register.room s j.file.main=left at c
    subst cash net left m
    have w := (greatest j s _).mp rfl
    exact ⟨_,t,rfl,rfl,(conservation t.2).1,w.1,w.2,x,h,g⟩
  · rintro ⟨s,t,rfl,rfl,w,g,h,x,p,b⟩
    have eq := (greatest j s _).mpr ⟨g,h⟩
    subst m
    exact ⟨_,(row_iff ..).mpr ⟨n,s,t,rfl⟩,rfl,rfl,
      Nat.add_right_cancel ((conservation t.2).1.trans w.symm),
      rfl,rfl,(limits_iff v t.2 _).mpr ⟨x,p,b⟩⟩

end Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
