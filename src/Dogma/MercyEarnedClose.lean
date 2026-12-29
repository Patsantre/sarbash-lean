import Dogma.MercyEarnedPact




set_option autoImplicit false
namespace Dogma.MercyEvent.Earned

def terminal (h : History) (p : Mercy.Pact) (xs : List Mercy.Interest) :=
  if receipts h && h.claim.missed.earlier p.signed && prior h p.id p.signed &&
      (paid h+p.remission==h.claim.original) &&
      Mercy.agrees .contract {p with debtorYes:=true} (fee h) (cut h) xs then
    if p.debtorYes then some (Report.mk (.pact p.signed) h.claim.original (paid h) 0 p.remission 0)
    else some (Report.mk (.refused p.signed) h.claim.original (paid h) 0 0 p.remission)
  else none

def EndCase (h : History) (p : Mercy.Pact) (xs : List Mercy.Interest) (z : Report) :=
  Receipts h ∧ h.claim.missed.earlier p.signed=true ∧
  (∀ e ∈ h.payments, e.uid≠p.id ∧ e.time.earlier p.signed=true) ∧
  Received (fee h) (cut h) h.payments z.received ∧
  z.received+p.remission=h.claim.original ∧
  ((Mercy.Agreement .contract p (fee h) (cut h) xs ∧
    z=⟨.pact p.signed,h.claim.original,z.received,0,p.remission,0⟩) ∨
   (p.debtorYes=false ∧ Mercy.Agreement .contract {p with debtorYes:=true} (fee h) (cut h) xs ∧
    z=⟨.refused p.signed,h.claim.original,z.received,0,0,p.remission⟩))

theorem final_iff (h p xs z) : terminal h p xs=some z ↔ EndCase h p xs z := by
  have split (b) (a d : Option Report) :
      (if b=true then a else d)=some z ↔ b=true ∧ a=some z ∨ b=false ∧ d=some z := by
    cases b <;> simp
  have acc : Mercy.Agreement .contract p (fee h) (cut h) xs ↔
      p.debtorYes=true ∧ Mercy.Agreement .contract {p with debtorYes:=true} (fee h) (cut h) xs := by
    cases a : p.debtorYes <;> simp [Mercy.Agreement,a]
  rw [terminal,Defects.if_result]
  simp only [split,Bool.and_eq_true,receipts_iff,prior_iff,
    beq_iff_eq,Mercy.agreement,Option.some.injEq,EndCase,acc,←received_iff,paid,and_assoc]
  constructor
  · rintro ⟨r,t,k,m,a,⟨b,rfl⟩|⟨b,rfl⟩⟩
    · exact ⟨r,t,k,rfl,m,.inl ⟨b,a,rfl⟩⟩
    · exact ⟨r,t,k,rfl,m,.inr ⟨b,a,rfl⟩⟩
  · rintro ⟨r,t,k,e,m,⟨b,a,j⟩|⟨b,a,j⟩⟩
    · exact ⟨r,t,k,by rw [e];exact m,a,.inl ⟨b,by rw [e];exact j.symm⟩⟩
    · exact ⟨r,t,k,by rw [e];exact m,a,.inr ⟨b,by rw [e];exact j.symm⟩⟩

def pact (h : History) (p : Mercy.Pact) (xs : List Mercy.Interest) :=
  (amount h.claim).bind fun n =>
    let g := charged h n
    if paid g+p.remission=n then terminal g p xs else afterBreach g (.express p xs)

theorem pact_iff (h p xs z) :
    pact h p xs=some z ↔ ∃ n, Accrued h.claim n ∧
      (Subsequent (charged h n) (.express p xs) z ∨ EndCase (charged h n) p xs z) := by
  simp only [pact,Option.bind_eq_some,amount_iff]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  dsimp only
  have whole (a : EndCase (charged h n) p xs z) : paid (charged h n)+p.remission=n := by
    have v := (received_iff ..).mpr a.2.2.2.1
    unfold paid
    rw [v]
    exact a.2.2.2.2.1
  have rest (a : Subsequent (charged h n) (.express p xs) z) :
      paid (charged h n)+p.remission<n := a.2.2.2.2.1
  split
  · next eq => rw [final_iff,or_iff_right (fun a => (Nat.ne_of_lt (rest a)) eq)]
  · next ne => rw [next_iff,or_iff_left (fun a => ne (whole a))]

theorem preserves (h p xs z) (a : settle h (.express p xs)=some z) :
    pact h p xs=some z := by
  obtain ⟨n,b,c⟩ := (settle_iff ..).mp a
  exact (pact_iff ..).mpr ⟨n,b,.inl c⟩

end Dogma.MercyEvent.Earned
