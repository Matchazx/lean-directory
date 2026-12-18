import LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have hb : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) (b : β)
      (t : SvmState), SolanaM.bind m f s = .ok b t ↔ ∃ x u, m s = .ok x u ∧ f x u = .ok b t := by
    intro α β m f s b t
    unfold SolanaM.bind
    cases m s with
    | ok x u =>
      constructor
      · intro h; exact ⟨_, _, rfl, h⟩
      · rintro ⟨x', u', hx, h⟩; cases hx; exact h
    | err c u => simp
  have hp : ∀ {α : Type} (x : α) (s : SvmState) (b : α) (t : SvmState),
      SolanaM.pure x s = .ok b t ↔ x = b ∧ s = t := by
    intros; simp [SolanaM.pure]
  have hf : ∀ {α : Type} (c : UInt64) (s : SvmState) (b : α) (t : SvmState),
      (SolanaM.fail c : SolanaM α) s = .ok b t ↔ False := by
    intros; simp [SolanaM.fail]
  have hi : ∀ {α : Type} (c : Prop) [Decidable c] (X Y : SolanaM α) (s : SvmState) (b : α)
      (t : SvmState), (if c then X else Y) s = .ok b t ↔ (c ∧ X s = .ok b t) ∨ (¬c ∧ Y s = .ok b t) := by
    intros; split <;> simp_all
  unfold LeanBunker.Action.decode LeanBunker.Action.takeOpt at h
  revert h
  simp only [bind, pure, SolanaM.require, loadU8, loadU64, rawLoadU8, rawLoadU64, hb, hp, hf, hi]
  simp only [or_imp, forall_exists_index, and_imp, true_and, and_false, or_false, SvmStep.ok.injEq,
    decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true]
  repeat' (first | (intro h; subst h) | intro _ | (apply And.intro))
  all_goals simp_all [UInt64.add_assoc, LeanBunker.RAW_PUBKEY_LEN, LeanBunker.Action.REPLACE_KEY_LEN]
  all_goals (first | rfl | decide)
