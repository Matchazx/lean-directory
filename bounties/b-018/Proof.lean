import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

/-- Run invariant for a proposal: no duplicated approvals, every approval is a
voter of the multisig, and once approved the approval list is at threshold. -/
def RunInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧
    (∀ k, k ∈ q.approved → ms.memberHasPermission k .vote = true) ∧
      (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

namespace RunInvProof

variable (ms : Multisig)

theorem approve_step (q q' : Proposal) (mem : Pubkey) (now : Int)
    (hinv : RunInv ms q)
    (h : proposalApprove ms q mem now = .ok q') :
    RunInv ms q' := by
  obtain ⟨hnd, hperm, hthr⟩ := hinv
  have hvote := (proposalApprove_requires_vote ms q q' mem now h).2
  have hthr' : ∀ ts, q'.status = .approved ts → ms.threshold ≤ q'.approved.length :=
    fun ts ht => proposalApprove_approved_implies_threshold ms q q' mem now ts h ht
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotA
      have hnotMem : mem ∉ q.approved := fun hmem => hnotA (List.contains_iff_mem.mpr hmem)
      cases h
      refine ⟨nodup_insertKeySorted_of_not_mem mem q.approved hnd hnotMem, ?_, ?_⟩
      · intro k hk
        rw [mem_insertKeySorted] at hk
        rcases hk with hk | hk
        · subst hk; exact hvote
        · exact hperm k hk
      · intro ts ht
        exact hthr' ts ht
  | _ => rw [hst] at h; cases h

theorem reject_step (q q' : Proposal) (mem : Pubkey) (now : Int)
    (hinv : RunInv ms q)
    (h : proposalReject ms q mem now = .ok q') :
    RunInv ms q' := by
  obtain ⟨hnd, hperm, hthr⟩ := hinv
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      refine ⟨nodup_removeKey mem q.approved hnd, ?_, ?_⟩
      · intro k hk
        exact hperm k (mem_removeKey_imp mem k q.approved hk)
      · intro ts ht
        by_cases hcut : (insertKeySorted mem q.rejected).length ≥ ms.cutoff
        · simp [hcut] at ht
        · simp [hcut] at ht
  | _ => rw [hst] at h; cases h

theorem step_inv (q q' : Proposal) (v : Bool × Pubkey × Int)
    (hinv : RunInv ms q)
    (h : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) = .ok q') :
    RunInv ms q' := by
  obtain ⟨b, mem, now⟩ := v
  cases b
  · exact reject_step ms q q' mem now hinv h
  · exact approve_step ms q q' mem now hinv h

theorem run_inv : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
    RunInv ms q →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok q' →
      RunInv ms q' := by
  intro vs
  induction vs with
  | nil =>
      intro q q' hinv h
      have h' : (Except.ok q : Except MultisigError Proposal) = Except.ok q' := h
      cases h'
      exact hinv
  | cons v vs ih =>
      intro q q' hinv h
      rw [List.foldlM_cons] at h
      cases hf : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                  else proposalReject ms q v.2.1 v.2.2) with
      | error e => rw [hf] at h; cases h
      | ok q1 =>
          rw [hf] at h
          have hrest : vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
              if v.1 then proposalApprove ms q v.2.1 v.2.2
              else proposalReject ms q v.2.1 v.2.2) q1 = .ok q' := h
          exact ih q1 q' (step_inv ms q q1 v hinv hf) hrest

end RunInvProof

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hbase : p0.approved = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, by simp⟩
  have hinv : RunInv ms p0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hbase.1]; exact List.nodup_nil
    · intro k hk
      rw [hbase.1] at hk
      simp at hk
    · intro ts' ht
      rw [hbase.2] at ht
      cases ht
  have hfin := RunInvProof.run_inv ms votes p0 p hinv hrun
  exact ⟨hfin.1, hfin.2.1, hfin.2.2 ts happ⟩
