import OMAStatements.S_wp_first_move_advantage_in_chess

/-!
# Switch losses in finite chess

Author of the new results in namespace ChessSwitch: @rdrd111 with Codex, GPT-6.
This is a research note, not a proof of the initial draw.

ChessSwitch.mandatory_limit bounds all games by 17697 plies.
ChessSwitch.defense_limit bounds games where one specified defender uses claims by 11797 plies.
ChessSwitch.exact_reduction gives necessary and sufficient finite obligations for the official target.
Positive fuel counts the root inspection. The two obligations are still open.

Base lemmas up to and including ChessFacingBudget by @ipt01titus.
Source: https://github.com/lefttosolve2/open-math-agents/pull/193336
File proofs/wp-first-move-advantage-in-chess.R2.H3.lean, omitting the reduction
dependency and the last section. The declarations stationary_loss, count,
and count_drop have been made public for use below.
-/

namespace ChessMoveDecisions
open OMA.S_wp_first_move_advantage_in_chess

private def strictly (x y z : ℤ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

private def middle (a m c : Square) : Prop :=
  (fileOf a = fileOf c ∧ fileOf m = fileOf a ∧ strictly (rankOf a) (rankOf m) (rankOf c)) ∨
  (strictly (fileOf a) (fileOf m) (fileOf c) ∧
    ((rankOf m = rankOf a ∧ rankOf c = rankOf a) ∨
    (rankOf m - rankOf a = fileOf m - fileOf a ∧ rankOf c - rankOf a = fileOf c - fileOf a) ∨
    (rankOf m - rankOf a = fileOf a - fileOf m ∧ rankOf c - rankOf a = fileOf a - fileOf c))) ∨
  (fileOf a = fileOf c ∧ rankOf a = rankOf c ∧ fileOf m = fileOf a ∧ rankOf m = rankOf a)

private theorem middle_iff (a m c : Square) : middle a m c ↔ Between a m c := by
  constructor
  · intro h
    rcases h with ⟨_, _, hi | hi⟩ | ⟨lo | lo, flat | up | down⟩ | same
    · exact ⟨0, 1, rankOf m - rankOf a, rankOf c - rankOf a, by simp_all⟩
    · exact ⟨0, -1, rankOf a - rankOf m, rankOf a - rankOf c, by simp_all⟩
    · exact ⟨1, 0, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all⟩
    · exact ⟨1, 1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨1, -1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨-1, 0, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all⟩
    · exact ⟨-1, -1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨-1, 1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨0, 0, 1, 2, by simp_all⟩
  · rintro ⟨dx, dy, k, n, hx, hy, hk, hkn, hm, hr, hc, hcr⟩
    have X : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have Y : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases X with rfl | rfl | rfl <;> rcases Y with rfl | rfl | rfl <;>
      simp only [Int.mul_neg, mul_one, mul_zero, add_zero] at * <;>
      unfold middle strictly <;> omega

instance (a m c : Square) : Decidable (Between a m c) := by
  let : Decidable (middle a m c) := by unfold middle strictly; infer_instance
  exact decidable_of_iff _ (middle_iff a m c)
instance (b : Board) (a c : Square) : Decidable (Clear b a c) := by unfold Clear; infer_instance
instance (b : Board) (pc : Piece) (a c : Square) : Decidable (Reaches b pc a c) := by
  cases pc with
  | mk color kind =>
    cases kind <;> simp only [Reaches, KingStep, RookLine, BishopLine, KnightJump, PawnDiagonal] <;> infer_instance

private def existsPiece (s : Option Piece) (P : Piece → Prop) [DecidablePred P] :
    Decidable (∃ q, s = some q ∧ P q) := by
  cases s with
  | none => exact isFalse (by simp)
  | some q => exact decidable_of_iff (P q) (by simp)
instance (b : Board) (col : Color) (c : Square) : Decidable (Attacked b col c) := by
  unfold Attacked
  let : DecidablePred (fun a => ∃ pc, b a = some pc ∧ pc.color = col ∧ Reaches b pc a c) :=
    fun a => existsPiece (b a) _
  infer_instance
instance (b : Board) (col : Color) : Decidable (InCheck b col) := by unfold InCheck; infer_instance
end ChessMoveDecisions

namespace ChessPawnHistory
open OMA.S_wp_first_move_advantage_in_chess

def advance (c : Color) (s : Square) : ℤ :=
  match c with
  | .white => rankOf s
  | .black => 7 - rankOf s

private theorem update_pawn {b : Board} {c : Color} {t s : Square} {v : Option Piece}
    (hv : v ≠ some ⟨c,.pawn⟩)
    (h : Function.update b s v t = some ⟨c,.pawn⟩) : b t = some ⟨c,.pawn⟩ := by
  by_cases e : t = s <;> simp_all

private theorem play_pawn_source {p : Position} {m : Move} {c : Color} {t : Square}
    (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
    (t = m.dst ∧ (p.board m.src).map (fun pc => match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece) | none => pc) = some ⟨c,.pawn⟩) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have hb : b₂ t = some ⟨c,.pawn⟩ := by
    change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _ at h
    split at h
    · exact update_pawn (by simp) (update_pawn (by simp) h)
    · split at h
      · exact update_pawn (by simp) (update_pawn (by simp) h)
      · exact h
  have hb₁ : b₁ t = some ⟨c,.pawn⟩ := by
    dsimp only [b₂] at hb
    split at hb
    · exact update_pawn (by simp) hb
    · exact hb
  by_cases ed : t = m.dst
  · exact Or.inr ⟨ed, by change moved = _; simpa only [b₁, ed, Function.update_self] using hb₁⟩
  · have hh : Function.update p.board m.src none t = some ⟨c,.pawn⟩ := by
      simpa only [b₁, Function.update_of_ne ed] using hb₁
    by_cases es : t = m.src
    · simp [es] at hh
    · exact Or.inl ⟨es, by simpa only [Function.update_of_ne es] using hh⟩

private theorem pawn_advanced {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with a|a|a
  · have h := a.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

private theorem no_pawn_promotion {p : Position} {m : Move} (hm : PseudoLegal p m) :
    m.promotion ≠ some .pawn := by
  obtain ⟨pc, _, _, _, how⟩ := hm
  split at how
  · have h := how.2
    split at h <;> simp_all
    rcases h with h | h | h | h <;> simp_all
  · simp [how.1]

/-- Every surviving pawn either already stood here or arrived from a strictly
earlier rank in its own direction. This covers promotion, en passant and castling. -/
theorem pawn_trace {p : Position} {m : Move} {c : Color} {t : Square}
    (hl : Legal p m) (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
      (t = m.dst ∧ p.board m.src = some ⟨c,.pawn⟩ ∧ advance c m.src < advance c t) := by
  rcases play_pawn_source h with ho | ⟨rfl, moved⟩
  · exact Or.inl ho
  have no := no_pawn_promotion hl.1
  obtain ⟨pc, hs, turn, _, how⟩ := hl.1
  cases pr : m.promotion with
  | some k =>
    simp [hs, pr] at moved
    obtain ⟨_, rfl⟩ := moved
    exact (no pr).elim
  | none =>
    have eq : pc = ⟨c,.pawn⟩ := by simpa [hs, pr] using moved
    subst pc
    have mp : PawnMove p m := by simpa using how
    change c = p.turn at turn
    exact Or.inr ⟨rfl, hs, turn.symm ▸ pawn_advanced mp⟩

end ChessPawnHistory

namespace ChessCaptureHistory
open OMA.S_wp_first_move_advantage_in_chess
open Finset

def occupied : Option Piece → ℤ
  | none => 0
  | some _ => 1
def material (b : Board) : ℤ := ∑ s, occupied (b s)

theorem occ_nonnegative (v : Option Piece) : 0 ≤ occupied v := by cases v <;> simp [occupied]
theorem occ_pos {v : Option Piece} (h : v ≠ none) : occupied v = 1 := by cases v <;> simp_all [occupied]
theorem material_update (b : Board) (s : Square) (v : Option Piece) :
    material (Function.update b s v) = material b + occupied v - occupied (b s) := by
  let f := fun t => occupied (Function.update b s v t)
  let k := fun t => occupied (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = occupied v := by simp [f]
  have hk : k s = occupied (b s) := rfl
  omega

private theorem rook_shift (b : Board) (a t : Square) (c : Color)
    (h : b a = some ⟨c,.rook⟩) :
    material (Function.update (Function.update b a none) t (some ⟨c,.rook⟩)) ≤ material b := by
  rw [material_update, material_update, h]
  have := occ_nonnegative (Function.update b a none t)
  simp only [occupied] at *
  omega

theorem short_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (6, homeRank p.turn)) :
    p.board (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · exact castle.2.2.2.2.1
  · have := castle.2.1
    simp [t] at this

theorem long_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (2, homeRank p.turn)) :
    p.board (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · have := castle.2.1
    simp [t] at this
  · exact castle.2.2.2.2.1

theorem material_move {p : Position} {m : Move} (hm : Legal p m) :
    material (play p m).board ≤ material p.board - occupied (p.board m.dst) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : material b₁ = material p.board - occupied (p.board m.dst) := by
    dsimp only [b₁]
    rw [material_update, material_update, Function.update_of_ne sep, hs]
    simp [moved, hs, occupied]
  have ep : material b₂ ≤ material b₁ := by
    dsimp only [b₂]
    split
    · rw [material_update]
      have := occ_nonnegative (b₁ (m.dst.1,m.src.2))
      simp only [occupied] at *
      omega
    · rfl
  rw [← base]
  apply le_trans _ ep
  change material (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply rook_shift
    have old := short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply rook_shift
      have old := long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

end ChessCaptureHistory

namespace ChessBareKing
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory

def Allowed (c : Color) (v : Option Piece) : Prop :=
  ∀ pc, v = some pc → pc.color = c → pc.kind = .king
def Bare (c : Color) (b : Board) : Prop := ∀ s, Allowed c (b s)
def LastSafe (p : Position) : Prop := ¬ InCheck p.board p.turn.other

private theorem empty_allowed (c : Color) : Allowed c none := by simp [Allowed]
private theorem update_bare {b : Board} {c : Color} (bare : Bare c b) {v : Option Piece}
    (good : Allowed c v) (s : Square) : Bare c (Function.update b s v) := by
  intro t
  by_cases eq : t = s
  · simpa [eq] using good
  · simpa [Function.update_of_ne eq] using bare t

theorem bare_next {p : Position} {m : Move} {c : Color} (hm : Legal p m) (bare : Bare c p.board) :
    Bare c (play p m).board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, _, how⟩ := hm.1
  have good : Allowed c moved := by
    intro q hq cq
    cases pr : m.promotion with
    | none =>
      have eq : pc = q := by simpa [moved, hs, pr] using hq
      subst q
      exact bare _ _ hs cq
    | some k =>
      have eq : (⟨pc.color,k⟩ : Piece) = q := by simpa [moved, hs, pr] using hq
      subst q
      have king := bare _ _ hs cq
      have notPawn : pc.kind ≠ .pawn := by simp [king]
      rw [if_neg notPawn] at how
      simp [how.1] at pr
  have b1good : Bare c b₁ := update_bare (update_bare bare (empty_allowed _) _) good _
  have b2good : Bare c b₂ := by
    dsimp only [b₂]
    split
    · exact update_bare b1good (empty_allowed _) _
    · exact b1good
  change Bare c (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂))
  split
  · rename_i h
    obtain ⟨hk,src,dst⟩ := h
    have rook := short_rook hm hk src dst
    apply update_bare (update_bare b2good (empty_allowed _) _)
    intro q eq col
    cases eq
    exact bare _ _ rook col
  · split
    · rename_i h
      obtain ⟨hk,src,dst⟩ := h
      have rook := long_rook hm hk src dst
      apply update_bare (update_bare b2good (empty_allowed _) _)
      intro q eq col
      cases eq
      exact bare _ _ rook col
    · exact b2good

theorem last_safe_next {p : Position} {m : Move} (hm : Legal p m) : LastSafe (play p m) := by
  have eq : p.turn.other.other = p.turn := by cases p.turn <;> rfl
  change ¬ InCheck (play p m).board p.turn.other.other
  rw [eq]
  exact hm.2

private theorem king_step_symm {s t : Square} (h : KingStep s t) : KingStep t s := by
  have swap (a b : ℤ) : (b-a).natAbs = (a-b).natAbs := by
    rw [show b-a = -(a-b) by omega, Int.natAbs_neg]
  exact ⟨h.1.symm, by simpa only [fileDist, swap (fileOf s) (fileOf t)] using h.2.1,
    by simpa only [rankDist, swap (rankOf s) (rankOf t)] using h.2.2⟩

theorem bare_check_is_mutual {b : Board} {c : Color} (bare : Bare c.other b) (check : InCheck b c) :
    InCheck b c.other := by
  obtain ⟨k, hk, s, pc, hs, col, att⟩ := check
  have kind := bare s pc hs col
  have eq : pc = ⟨c.other,.king⟩ := by cases pc; simp_all
  subst pc
  refine ⟨s,hs,k,⟨c,.king⟩,hk,?_,king_step_symm att⟩
  cases c <;> rfl

theorem both_bare_dead {p : Position} (w : Bare .white p.board) (b : Bare .black p.board)
    (safe : LastSafe p) : Dead p := by
  rintro ⟨q,path,mate⟩
  have all : Bare .white q.board ∧ Bare .black q.board ∧ LastSafe q := by
    clear mate
    induction path with
    | refl => exact ⟨w,b,safe⟩
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact ⟨bare_next hm ih.1,bare_next hm ih.2.1,last_safe_next hm⟩
  have bare : Bare q.turn.other q.board := by cases q.turn <;> first | exact all.1 | exact all.2.1
  exact all.2.2 (bare_check_is_mutual bare mate.1)

end ChessBareKing

namespace ChessKingsPersist
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory

/-- The extra square erased by an en-passant capture holds the last mover's pawn. -/
def EpSound (p : Position) : Prop :=
  ∀ s d : Square, p.enPassant = some d → PawnDiagonal p.turn s d →
    p.board (d.1,s.2) = some ⟨p.turn.other,.pawn⟩

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private theorem file_eq {s t : Square} (h : fileOf s = fileOf t) : s.1 = t.1 :=
  Fin.ext (by unfold fileOf at h; exact_mod_cast h)

private theorem ep_geometry {p : Position} {m : Move} (pawn : PawnMove p m)
    (rank : m.src.2 = pawnRank p.turn) (dist : rankDist m.src m.dst = 2) :
    m.dst.1 = m.src.1 ∧ m.promotion = none ∧
      ∀ s : Square, PawnDiagonal p.turn.other s (m.src.1,passedRank p.turn) →
        s.2 = m.dst.2 := by
  have two : fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + 2 * forward p.turn := by
    rcases pawn.1 with h | h | h
    · have step := h.2.1
      cases ht : p.turn <;> simp [ht,forward,rankDist,step] at dist
    · exact ⟨h.1,h.2.2.1⟩
    · have step := h.1.2
      cases ht : p.turn <;> simp [ht,forward,rankDist,step] at dist
  have step := two.2
  have src : m.src.2.val = (pawnRank p.turn).val := congrArg Fin.val rank
  have near : m.dst.2 ≠ lastRank p.turn := by
    intro eq
    have tar := congrArg Fin.val eq
    cases t : p.turn <;> simp [t,pawnRank,lastRank,rankOf,forward] at * <;> omega
  refine ⟨file_eq two.1,by simpa [near] using pawn.2,?_⟩
  intro s diag
  have relation := diag.2
  apply Fin.ext
  cases t : p.turn <;> simp [t,pawnRank,passedRank,rankOf,forward,Color.other] at * <;> omega

theorem ep_next {p : Position} {m : Move} (hm : Legal p m) : EpSound (play p m) := by
  intro s d ep diag
  change (if _ then some (m.src.1,passedRank p.turn) else none) = some d at ep
  split at ep
  · rename_i h
    obtain ⟨pawn,start,dist⟩ := h
    cases ep
    obtain ⟨file,prom,ranks⟩ := ep_geometry (as_pawn hm pawn) start dist
    have sq : (m.src.1,s.2) = m.dst := Prod.ext file.symm (ranks s diag)
    change (play p m).board (m.src.1,s.2) = some ⟨p.turn.other.other,.pawn⟩
    rw [sq]
    have other : p.turn.other.other = p.turn := by cases p.turn <;> rfl
    simp [play,pawn,prom,file,other]
  · contradiction

private theorem cannot_take_king {p : Position} {m : Move} (hm : Legal p m)
    (safe : ChessBareKing.LastSafe p) (c : Color) : p.board m.dst ≠ some ⟨c,.king⟩ := by
  intro h
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  have diff := dst _ h
  change c ≠ p.turn at diff
  have co : c = p.turn.other := by cases c <;> cases t : p.turn <;> simp_all [Color.other]
  subst c
  have other : p.turn.other.other = p.turn := by cases p.turn <;> rfl
  apply safe
  refine ⟨m.dst,h,m.src,pc,hs,turn.trans other.symm,?_⟩
  split at how
  · rename_i pawn
    change PawnMove p m at how
    rcases how.1 with straight | double | diagonal
    · simp [straight.2.2] at h
    · simp [double.2.2.2.1] at h
    · simpa [Reaches,pawn,turn] using diagonal.1
  · rcases how.2 with normal | ⟨_,short | long⟩
    · exact normal
    · rw [short.2.1,short.2.2.2.2.2.2.1] at h
      contradiction
    · rw [long.2.1,long.2.2.2.2.2.2.1] at h
      contradiction

theorem castle_short {p : Position} {m : Move} (hm : Legal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) (src : m.src = (4,homeRank p.turn))
    (dst : m.dst = (6,homeRank p.turn)) : CastleShort p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [king] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (short | long)
  · have := step.2.1
    norm_num [src,dst,fileDist,fileOf] at this
  · exact short
  · have := long.2.1
    simp [dst] at this

theorem castle_long {p : Position} {m : Move} (hm : Legal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) (src : m.src = (4,homeRank p.turn))
    (dst : m.dst = (2,homeRank p.turn)) : CastleLong p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [king] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (short | long)
  · have := step.2.1
    norm_num [src,dst,fileDist,fileOf] at this
  · have := short.2.1
    simp [dst] at this
  · exact long

theorem king_next {p : Position} {m : Move} (hm : Legal p m)
    (safe : ChessBareKing.LastSafe p) (ep : EpSound p) (c : Color)
    (king : ∃ k, p.board k = some ⟨c,.king⟩) :
    ∃ k, (play p m).board k = some ⟨c,.king⟩ := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨k,hk⟩ := king
  have base : ∃ t, b₁ t = some ⟨c,.king⟩ := by
    by_cases atSrc : k = m.src
    · subst k
      obtain ⟨pc, hs, _, _, how⟩ := hm.1
      rw [hk] at hs
      cases hs
      simp only [reduceCtorEq,if_false] at how
      exact ⟨m.dst,by simp [b₁,moved,hk,how.1]⟩
    · have atDst : k ≠ m.dst := fun e => cannot_take_king hm safe c (e ▸ hk)
      exact ⟨k,by simp [b₁,Function.update_of_ne atSrc,Function.update_of_ne atDst,hk]⟩
  obtain ⟨t,ht⟩ := base
  have mid : b₂ t = some ⟨c,.king⟩ := by
    dsimp only [b₂]
    split
    · rename_i h
      obtain ⟨pawn,file,empty⟩ := h
      have move := (as_pawn hm pawn).1
      have geom : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
        rcases move with straight | double | ⟨diag,capture | target⟩
        · exact (file (file_eq straight.1).symm).elim
        · exact (file (file_eq double.1).symm).elim
        · obtain ⟨_,h,_⟩ := capture
          simp [empty] at h
        · exact ⟨diag,target⟩
      have victim := ep m.src m.dst geom.2 geom.1
      have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
      have dd : (m.dst.1,m.src.2) ≠ m.dst := by
        intro eq
        have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
        have step := geom.1.2
        cases col : p.turn <;> simp [col,forward,rankOf] at * <;> omega
      have v : b₁ (m.dst.1,m.src.2) = some ⟨p.turn.other,.pawn⟩ := by
        simp [b₁,Function.update_of_ne dd,Function.update_of_ne ds,victim]
      have ne : t ≠ (m.dst.1,m.src.2) := by intro eq; subst t; simp [v] at ht
      rwa [Function.update_of_ne ne]
    · exact ht
  refine ⟨t,?_⟩
  change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _
  split
  · rename_i h
    obtain ⟨king,src,dst⟩ := h
    have castle := castle_short hm king src dst
    have noep : b₂ = b₁ := by simp [b₂,king]
    have rook : b₂ (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
      simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.1
    have empty : b₂ (5,homeRank p.turn) = none := by
      simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.2.1
    have a : t ≠ (7,homeRank p.turn) := by intro eq; subst t; simp [rook] at mid
    have b : t ≠ (5,homeRank p.turn) := by intro eq; subst t; simp [empty] at mid
    rwa [Function.update_of_ne b,Function.update_of_ne a]
  · split
    · rename_i h
      obtain ⟨king,src,dst⟩ := h
      have castle := castle_long hm king src dst
      have noep : b₂ = b₁ := by simp [b₂,king]
      have rook : b₂ (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
        simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.1
      have empty : b₂ (3,homeRank p.turn) = none := by
        simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.2.2.2.1
      have a : t ≠ (0,homeRank p.turn) := by intro eq; subst t; simp [rook] at mid
      have b : t ≠ (3,homeRank p.turn) := by intro eq; subst t; simp [empty] at mid
      rwa [Function.update_of_ne b,Function.update_of_ne a]
    · exact mid

structure Valid (p : Position) : Prop where
  lastSafe : ChessBareKing.LastSafe p
  ep : EpSound p
  kings : ∀ c : Color, ∃ k, p.board k = some ⟨c,.king⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem initial_valid : Valid initial.pos := by
  constructor
  · change ¬ InCheck initial.pos.board .black
    decide
  · intro s d h
    cases h
  · intro c
    cases c with
    | white => exact ⟨(4,0),rfl⟩
    | black => exact ⟨(4,7),rfl⟩

theorem next_valid {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    Valid (play p m) :=
  ⟨ChessBareKing.last_safe_next hm,ep_next hm,fun c => king_next hm v.lastSafe v.ep c (v.kings c)⟩

theorem dead_of_material_le_two {p : Position} (v : Valid p) (few : material p.board ≤ 2) :
    Dead p := by
  obtain ⟨w,hw⟩ := v.kings .white
  obtain ⟨b,hb⟩ := v.kings .black
  have wb : w ≠ b := by intro eq; subst w; simp [hb] at hw
  have bare (c : Color) : ChessBareKing.Bare c p.board := by
    intro s pc eq _
    by_contra nonking
    have sw : s ≠ w := by intro e; subst s; rw [hw] at eq; cases eq; exact nonking rfl
    have sb : s ≠ b := by intro e; subst s; rw [hb] at eq; cases eq; exact nonking rfl
    have sub : ({s,w,b} : Finset Square) ⊆ Finset.univ := Finset.subset_univ _
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => occupied (p.board t)) sub
      (by intro t _ _; exact occ_nonnegative _)
    change _ ≤ material p.board at bound
    simp [sw,sb,wb,eq,hw,hb,occupied] at bound
    omega
  exact ChessBareKing.both_bare_dead (bare .white) (bare .black) v.lastSafe

end ChessKingsPersist

namespace ChessResourceBudget
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessCaptureHistory
open Finset

def distance (c : Color) (s : Square) : ℤ := 7 - advance c s

private theorem distance_nonnegative (c : Color) (s : Square) : 0 ≤ distance c s := by
  have := s.2.isLt
  cases c <;> dsimp [distance, advance, rankOf] <;> omega

private theorem pawn_advances {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with h | h | h
  · have := h.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have := h.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have := h.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

def squareDistance (c : Color) (p : Position) (s : Square) : ℤ :=
  if p.board s = some ⟨c,.pawn⟩ then distance c s else 0

def pawnMoves (c : Color) (p : Position) : ℤ := ∑ s, squareDistance c p s

theorem square_nonnegative (c : Color) (p : Position) (s : Square) : 0 ≤ squareDistance c p s := by
  unfold squareDistance
  split <;> first | exact distance_nonnegative _ _ | rfl

private theorem pairSum (f : Square → ℤ) {s d : Square} (hd : s ≠ d) :
    (∑ x, f x) = (∑ x ∈ (univ.erase s).erase d, f x) + f d + f s := by
  rw [((univ.erase s).sum_erase_add f (mem_erase.mpr ⟨hd.symm, mem_univ _⟩)),
      univ.sum_erase_add f (mem_univ _)]

private theorem outside {p : Position} {m : Move} {c : Color} (hm : Legal p m)
    (s : Square) (sd : s ≠ m.dst) : squareDistance c (play p m) s ≤ squareDistance c p s := by
  by_cases hp : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm hp with ⟨_, old⟩ | ⟨eq, _⟩
    · simp [squareDistance, hp, old]
    · exact (sd eq).elim
  · simpa [squareDistance, hp] using square_nonnegative c p s

theorem pawn_moves_strict {p : Position} {m : Move} {c : Color}
    (hm : Legal p m) (src : p.board m.src = some ⟨c,.pawn⟩) :
    pawnMoves c (play p m) < pawnMoves c p := by
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  rw [src] at hs
  cases hs
  change c = p.turn at turn
  have pm : PawnMove p m := by simpa using how
  have adv := pawn_advances pm
  rw [← turn] at adv
  have sep : m.src ≠ m.dst := fun e => dst _ (e ▸ src) turn
  have srcgone : (play p m).board m.src ≠ some ⟨c,.pawn⟩ := by
    intro hp
    rcases pawn_trace hm hp with ⟨bad,_⟩ | ⟨bad,_⟩
    · exact bad rfl
    · exact sep bad
  have impossible : p.board m.dst ≠ some ⟨c,.pawn⟩ := fun old => dst _ old turn
  have ss : 0 < distance c m.src := by
    have := distance_nonnegative c m.dst
    unfold distance at *
    omega
  have pair : squareDistance c (play p m) m.dst + squareDistance c (play p m) m.src <
      squareDistance c p m.dst + squareDistance c p m.src := by
    by_cases h : (play p m).board m.dst = some ⟨c,.pawn⟩
    · simp only [squareDistance, h, srcgone, impossible, src, if_false, if_true, distance]
      omega
    · simp only [squareDistance, h, srcgone, impossible, src, if_false, if_true]
      omega
  have rest : (∑ s ∈ (univ.erase m.src).erase m.dst, squareDistance c (play p m) s) ≤
      ∑ s ∈ (univ.erase m.src).erase m.dst, squareDistance c p s :=
    sum_le_sum (fun s hs => outside hm s (mem_erase.mp hs).1)
  unfold pawnMoves
  rw [pairSum _ sep, pairSum (squareDistance c p) sep]
  omega

theorem pawn_moves_le {p : Position} {m : Move} (hm : Legal p m) (c : Color) :
    pawnMoves c (play p m) ≤ pawnMoves c p := by
  by_cases src : p.board m.src = some ⟨c,.pawn⟩
  · exact (pawn_moves_strict hm src).le
  apply sum_le_sum
  intro s _
  by_cases h : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,bad,_⟩
    · simp [squareDistance, h, old]
    · exact (src bad).elim
  · simpa [squareDistance, h] using square_nonnegative c p s

/-- Each pawn move or capture spends at least one unit of this budget. -/
def budget (p : Position) : ℤ := pawnMoves .white p + pawnMoves .black p + material p.board

theorem budget_le {p : Position} {m : Move} (hm : Legal p m) :
    budget (play p m) ≤ budget p := by
  have w := pawn_moves_le hm .white
  have b := pawn_moves_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  omega

theorem reset_strict {p : Position} {m : Move} (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have w := pawn_moves_le hm .white
  have b := pawn_moves_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  rcases reset with pawn | capt
  · have s := pawn_moves_strict hm pawn
    cases t : p.turn <;> rw [t] at s <;> omega
  · rw [occ_pos capt] at d
    omega

theorem budget_initial : budget initial.pos = 128 := by decide

end ChessResourceBudget

namespace ChessFacingFiles
open OMA.S_wp_first_move_advantage_in_chess

/-- Some white pawn is strictly below some black pawn on this file. -/
def Facing (p : Position) (f : Fin 8) : Prop :=
  ∃ w b : Fin 8, w < b ∧ p.board (f,w) = some ⟨.white,.pawn⟩ ∧
    p.board (f,b) = some ⟨.black,.pawn⟩

instance (p : Position) (f : Fin 8) : Decidable (Facing p f) := by
  unfold Facing
  infer_instance

def DiagonalPawn (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1

def TakesPawn (p : Position) (m : Move) : Prop :=
  ∃ s : Square, (s = m.dst ∨ DiagonalPawn p m) ∧
    p.board s = some ⟨p.turn.other,.pawn⟩ ∧
    (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩ ∧
    0 < ChessResourceBudget.distance p.turn.other s

instance (p : Position) (m : Move) : Decidable (DiagonalPawn p m) := by
  unfold DiagonalPawn
  infer_instance

instance (p : Position) (m : Move) : Decidable (TakesPawn p m) := by
  unfold TakesPawn
  infer_instance

end ChessFacingFiles

namespace ChessFacingFiles
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessResourceBudget

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private def basic (p : Position) (m : Move) : Board :=
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  Function.update (Function.update p.board m.src none) m.dst moved

private def epBoard (p : Position) (m : Move) : Board :=
  if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
    Function.update (basic p m) (m.dst.1,m.src.2) none else basic p m

private theorem after_castle {p : Position} {m : Move} {c : Color} {t : Square}
    (hm : Legal p m) (havePawn : epBoard p m t = some ⟨c,.pawn⟩) :
    (play p m).board t = some ⟨c,.pawn⟩ := by
  let b₂ := epBoard p m
  change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _
  change b₂ t = _ at havePawn
  split
  · rename_i h
    obtain ⟨king,src,dst⟩ := h
    have castle := ChessKingsPersist.castle_short hm king src dst
    have noep : b₂ = basic p m := by simp [b₂,epBoard,king]
    have rook : b₂ (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
      simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.1
    have empty : b₂ (5,homeRank p.turn) = none := by
      simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.2.1
    have a : t ≠ (7,homeRank p.turn) := by intro eq; subst t; simp [rook] at havePawn
    have b : t ≠ (5,homeRank p.turn) := by intro eq; subst t; simp [empty] at havePawn
    rwa [Function.update_of_ne b,Function.update_of_ne a]
  · split
    · rename_i h
      obtain ⟨king,src,dst⟩ := h
      have castle := ChessKingsPersist.castle_long hm king src dst
      have noep : b₂ = basic p m := by simp [b₂,epBoard,king]
      have rook : b₂ (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
        simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.1
      have empty : b₂ (3,homeRank p.turn) = none := by
        simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.2.2.2.1
      have a : t ≠ (0,homeRank p.turn) := by intro eq; subst t; simp [rook] at havePawn
      have b : t ≠ (3,homeRank p.turn) := by intro eq; subst t; simp [empty] at havePawn
      rwa [Function.update_of_ne b,Function.update_of_ne a]
    · exact havePawn

private theorem diagonal_of_ep {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1)
    (empty : p.board m.dst = none) : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
  have move := (as_pawn hm pawn).1
  rcases move with straight | double | ⟨diag,capture | target⟩
  · have eq := straight.1
    unfold fileOf at eq
    exact (file (Fin.ext (by exact_mod_cast eq.symm))).elim
  · have eq := double.1
    unfold fileOf at eq
    exact (file (Fin.ext (by exact_mod_cast eq.symm))).elim
  · obtain ⟨_,h,_⟩ := capture
    simp [empty] at h
  · exact ⟨diag,target⟩

theorem stationary_loss {p : Position} {m : Move} {c : Color} {t : Square}
    (hm : Legal p m) (ep : ChessKingsPersist.EpSound p)
    (src : t ≠ m.src) (old : p.board t = some ⟨c,.pawn⟩)
    (gone : (play p m).board t ≠ some ⟨c,.pawn⟩) :
    t.1 = m.dst.1 ∧ c = p.turn.other ∧ (t = m.dst ∨ DiagonalPawn p m) := by
  by_cases dst : t = m.dst
  · subst t
    have ne := hm.1.choose_spec.2.2.1 _ old
    have co : c = p.turn.other := by
      change c ≠ p.turn at ne
      cases c <;> cases h : p.turn <;> simp_all [Color.other]
    exact ⟨rfl,co,.inl rfl⟩
  · have base : basic p m t = some ⟨c,.pawn⟩ := by
      simp [basic,Function.update_of_ne src,Function.update_of_ne dst,old]
    have missing : epBoard p m t ≠ some ⟨c,.pawn⟩ := fun good => gone (after_castle hm good)
    unfold epBoard at missing
    split at missing
    · rename_i cond
      obtain ⟨pawn,file,empty⟩ := cond
      by_cases eq : t = (m.dst.1,m.src.2)
      · subst t
        obtain ⟨diag,target⟩ := diagonal_of_ep hm pawn file empty
        have victim := ep _ _ target diag
        rw [old] at victim
        cases victim
        exact ⟨rfl,rfl,.inr ⟨pawn,file⟩⟩
      · exact (missing (by rwa [Function.update_of_ne eq])).elim
    · exact (missing base).elim

private theorem straight_survives {p : Position} {m : Move} {t : Square}
    (hm : Legal p m) (pawn : p.board m.src = some ⟨p.turn,.pawn⟩)
    (straight : m.src.1 = m.dst.1) (col : m.src.1 = t.1)
    (occupied : p.board t ≠ none) (ahead : advance p.turn m.src < advance p.turn t) :
    advance p.turn m.dst < advance p.turn t ∧ (play p m).board m.dst = some ⟨p.turn,.pawn⟩ := by
  have pm := as_pawn hm pawn
  have file : m.dst.1 = t.1 := straight.symm.trans col
  have order : advance p.turn m.dst < advance p.turn t := by
    rcases pm.1 with single | double | diagonal
    · have dd : m.dst.2.val ≠ t.2.val :=
        fun e => occupied ((Prod.ext file (Fin.ext e) : m.dst = t) ▸ single.2.2)
      have step := single.2.1
      cases co : p.turn <;> simp only [co,advance,rankOf,forward] at * <;> omega
    · have dd : m.dst.2.val ≠ t.2.val :=
        fun e => occupied ((Prod.ext file (Fin.ext e) : m.dst = t) ▸ double.2.2.2.1)
      have mid : t.2.val ≠ (passedRank p.turn).val := by
        intro eq
        have square : t = (m.src.1,passedRank p.turn) := Prod.ext col.symm (Fin.ext eq)
        exact occupied (square ▸ double.2.2.2.2)
      have start := congrArg Fin.val double.2.1
      have step := double.2.2.1
      cases co : p.turn <;> simp [co,pawnRank,passedRank,advance,rankOf,forward] at * <;> omega
    · have bad := diagonal.1.1
      simp [fileDist,fileOf,straight] at bad
  have near : m.dst.2 ≠ lastRank p.turn := by
    intro far
    have edge := congrArg Fin.val far
    have low := t.2.isLt
    cases co : p.turn <;> simp [co,advance,rankOf,lastRank] at * <;> omega
  have prom : m.promotion = none := by simpa [near] using pm.2
  exact ⟨order,by simp [play,pawn,prom,straight]⟩

theorem lost {p : Position} {m : Move} {f : Fin 8} (hm : Legal p m)
    (ep : ChessKingsPersist.EpSound p) (before : Facing p f) (after : ¬ Facing (play p m) f) :
    (f = m.src.1 ∧ DiagonalPawn p m) ∨ (f = m.dst.1 ∧ TakesPawn p m) := by
  obtain ⟨w,b,lt,hw,hb⟩ := before
  by_contra failure
  apply after
  have keep (c : Color) (t : Square) (tf : t.1 = f) (old : p.board t = some ⟨c,.pawn⟩)
      (pos : 0 < distance c t) (src : t ≠ m.src) : (play p m).board t = some ⟨c,.pawn⟩ := by
    by_contra gone
    obtain ⟨dst,col,reason⟩ := stationary_loss hm ep src old gone
    subst c
    exact failure (.inr ⟨tf.symm.trans dst, t,reason,old,gone,pos⟩)
  have wpos : 0 < distance .white (f,w) := by
    have := b.isLt
    change w.val < b.val at lt
    simp [distance,advance,rankOf]; omega
  have bpos : 0 < distance .black (f,b) := by
    change w.val < b.val at lt
    simp [distance,advance,rankOf]; omega
  by_cases ws : (f,w) = m.src
  · have pawn : p.board m.src = some ⟨.white,.pawn⟩ := ws ▸ hw
    obtain ⟨pc,hs,turn,_,_⟩ := hm.1
    rw [pawn] at hs
    cases hs
    change .white = p.turn at turn
    have fsrc : f = m.src.1 := congrArg Prod.fst ws
    have straight : m.src.1 = m.dst.1 := by
      by_contra diff
      exact failure (.inl ⟨fsrc,turn ▸ pawn,diff⟩)
    have bs : (f,b) ≠ m.src := by
      intro eq
      have e : b = w := congrArg Prod.snd (eq.trans ws.symm)
      exact (ne_of_lt lt) e.symm
    have h := straight_survives (t := (f,b)) hm (turn ▸ pawn) straight fsrc.symm
      (by simp [hb]) (by rw [← turn,← ws]; simp [advance,rankOf]; exact_mod_cast lt)
    refine ⟨m.dst.2,b,?_,?_,keep _ _ rfl hb bpos bs⟩
    · have order := h.1
      rw [← turn] at order
      change m.dst.2.val < b.val
      change (m.dst.2.val : ℤ) < (b.val : ℤ) at order
      omega
    · have atDst : (f,m.dst.2) = m.dst := Prod.ext (fsrc.trans straight) rfl
      simpa only [atDst,← turn] using h.2
  · by_cases bs : (f,b) = m.src
    · have pawn : p.board m.src = some ⟨.black,.pawn⟩ := bs ▸ hb
      obtain ⟨pc,hs,turn,_,_⟩ := hm.1
      rw [pawn] at hs
      cases hs
      change .black = p.turn at turn
      have fsrc : f = m.src.1 := congrArg Prod.fst bs
      have straight : m.src.1 = m.dst.1 := by
        by_contra diff
        exact failure (.inl ⟨fsrc,turn ▸ pawn,diff⟩)
      have h := straight_survives (t := (f,w)) hm (turn ▸ pawn) straight fsrc.symm
        (by simp [hw]) (by rw [← turn,← bs]; simp [advance,rankOf]; exact_mod_cast lt)
      refine ⟨w,m.dst.2,?_,keep _ _ rfl hw wpos ws,?_⟩
      · have order := h.1
        rw [← turn] at order
        change w.val < m.dst.2.val
        change (7 : ℤ) - m.dst.2.val < 7 - w.val at order
        omega
      · have atDst : (f,m.dst.2) = m.dst := Prod.ext (fsrc.trans straight) rfl
        simpa only [atDst,← turn] using h.2
    · exact ⟨w,b,lt,keep _ _ rfl hw wpos ws,keep _ _ rfl hb bpos bs⟩

end ChessFacingFiles

namespace ChessPawnCaptureCost
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessCaptureHistory
open ChessResourceBudget ChessKingsPersist Finset

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private theorem file_eq {s t : Square} (h : fileOf s = fileOf t) : s.1 = t.1 :=
  Fin.ext (by unfold fileOf at h; exact_mod_cast h)

private theorem enemy_not_source {p : Position} {m : Move} (hm : Legal p m) :
    p.board m.src ≠ some ⟨p.turn.other,.pawn⟩ := by
  obtain ⟨pc,hs,turn,_,_⟩ := hm.1
  intro h
  rw [h] at hs
  cases hs
  change p.turn.other = p.turn at turn
  cases t : p.turn <;> simp [t,Color.other] at turn

/-- If the opponent's pawn disappears from a particular square, all its unused
rank advances are lost. Other opposing pawns cannot move on this turn. -/
theorem victim_distance {p : Position} {m : Move} (hm : Legal p m) {s : Square}
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩) :
    pawnMoves p.turn.other (play p m) + distance p.turn.other s ≤ pawnMoves p.turn.other p := by
  let c := p.turn.other
  have monotone (t : Square) : squareDistance c (play p m) t ≤ squareDistance c p t := by
    by_cases h : (play p m).board t = some ⟨c,.pawn⟩
    · rcases pawn_trace hm h with ⟨_,prev⟩ | ⟨_,src,_⟩
      · simp [squareDistance,h,prev]
      · exact (enemy_not_source hm src).elim
    · simpa [squareDistance,h] using square_nonnegative c p t
  have rest := sum_le_sum (s := (univ : Finset Square).erase s)
    (fun t _ => monotone t)
  have oldSum := univ.sum_erase_add (squareDistance c p) (mem_univ s)
  have newSum := univ.sum_erase_add (squareDistance c (play p m)) (mem_univ s)
  have here : squareDistance c p s = distance c s := by simp [squareDistance,c,old]
  have zero : squareDistance c (play p m) s = 0 := by simp [squareDistance,c,gone]
  change (∑ t, squareDistance c (play p m) t) + distance c s ≤ ∑ t, squareDistance c p t
  rw [here] at oldSum
  rw [zero] at newSum
  omega

/-- A legal diagonal pawn move, including en passant, removes an opposing unit. -/
theorem diagonal_material {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1) :
    material (play p m).board + 1 ≤ material p.board := by
  by_cases taken : p.board m.dst = none
  · have diag : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
      rcases (as_pawn hm pawn).1 with straight | double | ⟨diagonal,capture | target⟩
      · exact (file (file_eq straight.1).symm).elim
      · exact (file (file_eq double.1).symm).elim
      · obtain ⟨_,h,_⟩ := capture
        simp [taken] at h
      · exact ⟨diagonal,target⟩
    have last := v.ep m.src m.dst diag.2 diag.1
    have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    have dd : (m.dst.1,m.src.2) ≠ m.dst := by
      intro eq
      have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
      have step := diag.1.2
      cases col : p.turn <;> simp [col,forward,rankOf] at * <;> omega
    have dstsrc : m.dst ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    let moved : Option Piece := (p.board m.src).map fun pc => match m.promotion with
      | some k => ⟨pc.color,k⟩ | none => pc
    have board : (play p m).board = Function.update
        (Function.update (Function.update p.board m.src none) m.dst moved) (m.dst.1,m.src.2) none := by
      cases h : m.promotion <;> simp [play,pawn,file,taken,moved,h]
    rw [board,material_update,material_update,material_update,
      Function.update_of_ne dd,Function.update_of_ne ds,Function.update_of_ne dstsrc,last,taken,pawn]
    cases promo : m.promotion <;> simp [moved,pawn,promo,occupied]
  · have h := material_move hm
    rw [occ_pos taken] at h
    omega

private theorem total_eq (p : Position) (c : Color) :
    budget p = pawnMoves c p + pawnMoves c.other p + material p.board := by
  cases c <;> simp [budget,Color.other,add_comm]

theorem diagonal_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1) :
    budget (play p m) + 2 ≤ budget p := by
  have d := diagonal_material v hm pawn file
  have own := pawn_moves_strict hm pawn
  have opp := pawn_moves_le hm p.turn.other
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

/-- Capturing a pawn whose remaining promotion distance is positive saves an
additional unit even if the captor is a nonpawn. -/
theorem victim_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) {s : Square}
    (whereTaken : s = m.dst ∨
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1))
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩)
    (distance_pos : 0 < distance p.turn.other s) :
    budget (play p m) + 2 ≤ budget p := by
  have own := pawn_moves_le hm p.turn
  have opp := victim_distance hm old gone
  have mat : material (play p m).board + 1 ≤ material p.board := by
    rcases whereTaken with rfl | ⟨pawn,file⟩
    · have h := material_move hm
      rw [old] at h
      simp only [occupied] at h
      omega
    · exact diagonal_material v hm pawn file
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

/-- A pawn taking an opposing unpromoted pawn can pay for two independent
file obstructions with a single capture. -/
theorem both_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) {s : Square}
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1)
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩)
    (distance_pos : 0 < distance p.turn.other s) :
    budget (play p m) + 3 ≤ budget p := by
  have own := pawn_moves_strict hm pawn
  have opp := victim_distance hm old gone
  have mat := diagonal_material v hm pawn file
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

end ChessPawnCaptureCost

namespace ChessFacingBudget
open OMA.S_wp_first_move_advantage_in_chess ChessResourceBudget ChessCaptureHistory
open ChessFacingFiles ChessKingsPersist
open Finset

def count (P : Fin 8 → Prop) [DecidablePred P] : ℤ :=
  ∑ f, if P f then 1 else 0

/-- A lost file is charged to its mover or its victim, each on one specified file. -/
theorem count_drop (P Q : Fin 8 → Prop) [DecidablePred P] [DecidablePred Q]
    (s d : Fin 8) (A B : Prop) [Decidable A] [Decidable B]
    (lost : ∀ f, P f → ¬ Q f → (f = s ∧ A) ∨ (f = d ∧ B)) :
    count P ≤ count Q + (if A then 1 else 0) + (if B then 1 else 0) := by
  let charge (f t : Fin 8) (weight : ℤ) := if f = t then weight else 0
  let x : ℤ := if A then 1 else 0
  let y : ℤ := if B then 1 else 0
  have xpos : 0 ≤ x := by dsimp [x]; split <;> decide
  have ypos : 0 ≤ y := by dsimp [y]; split <;> decide
  have step (f : Fin 8) : (if P f then (1:ℤ) else 0) ≤
      (if Q f then 1 else 0) + charge f s x + charge f d y := by
    have l : 0 ≤ charge f s x := by dsimp [charge]; split <;> omega
    have r : 0 ≤ charge f d y := by dsimp [charge]; split <;> omega
    by_cases hp : P f
    · by_cases hq : Q f
      · simp only [hp,hq,if_true]; omega
      · rcases lost f hp hq with ⟨eq,a⟩ | ⟨eq,b⟩
        · have e : charge f s x = 1 := by simp [charge,eq,x,a]
          simp only [hp,hq,if_true,if_false]; omega
        · have e : charge f d y = 1 := by simp [charge,eq,y,b]
          simp only [hp,hq,if_true,if_false]; omega
    · simp only [hp,if_false]
      split <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun f _ => step f)
  simpa [count,charge,Finset.sum_add_distrib,Finset.sum_ite_eq',x,y] using h

private theorem count_distance (P : Fin 8 → Prop) [DecidablePred P] (p : Position)
    (witness : ∀ f, P f → ∃ w, 0 < distance .white (f,w) ∧ p.board (f,w) = some ⟨.white,.pawn⟩) :
    count P ≤ pawnMoves .white p := by
  unfold count pawnMoves
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro f _
  by_cases h : P f
  · obtain ⟨w,dist,pawn⟩ := witness f h
    have pos : 1 ≤ squareDistance .white p (f,w) := by simp [squareDistance,pawn]; omega
    have sub := Finset.single_le_sum (s := Finset.univ)
      (f := fun r => squareDistance .white p (f,r)) (fun r _ => square_nonnegative _ _ _) (Finset.mem_univ w)
    simpa [h] using pos.trans sub
  · simp only [h, if_false]
    exact Finset.sum_nonneg (fun _ _ => square_nonnegative _ _ _)

def facingCount (p : Position) : ℤ := count (Facing p)

def budget (p : Position) : ℤ := ChessResourceBudget.budget p - facingCount p

theorem material_le_budget (p : Position) : material p.board ≤ budget p := by
  have own : facingCount p ≤ pawnMoves .white p := by
    apply count_distance
    intro f h
    obtain ⟨w,b,above,white,_⟩ := h
    refine ⟨w,?_,white⟩
    change 0 < 7 - (w.val : ℤ)
    have less : w.val < b.val := above
    have := b.isLt
    omega
  have opp : 0 ≤ pawnMoves .black p := sum_nonneg (fun _ _ => square_nonnegative _ _ _)
  unfold budget ChessResourceBudget.budget
  omega

private theorem spend {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    budget (play p m) +
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 1 else 0) ≤ budget p := by
  let reset : Prop := p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
  let _ : Decidable reset := inferInstanceAs (Decidable (_ ∨ _))
  have loss : facingCount p ≤ facingCount (play p m) +
        (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) :=
    count_drop (Facing p) (Facing (play p m)) m.src.1 m.dst.1 _ _ (fun _ => lost hm v.ep)
  have cost : ChessResourceBudget.budget (play p m) + (if reset then 1 else 0) +
      (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) ≤
      ChessResourceBudget.budget p := by
    by_cases diag : DiagonalPawn p m
    · by_cases victim : TakesPawn p m
      · simp only [diag,victim,if_true]
        obtain ⟨_,_,old,gone,pos⟩ := victim
        have h := ChessPawnCaptureCost.both_cost v hm diag.1 diag.2 old gone pos
        split <;> omega
      · have h := ChessPawnCaptureCost.diagonal_cost v hm diag.1 diag.2
        simp only [diag,victim,if_true,if_false]
        split <;> omega
    · by_cases victim : TakesPawn p m
      · simp only [diag,victim,if_false,if_true]
        obtain ⟨_,loc,old,gone,pos⟩ := victim
        have h := ChessPawnCaptureCost.victim_cost v hm loc old gone pos
        split <;> omega
      · simp only [diag,victim,if_false,add_zero]
        split
        · rename_i h
          have := ChessResourceBudget.reset_strict hm h
          omega
        · simpa using ChessResourceBudget.budget_le hm
  change budget (play p m) + (if reset then 1 else 0) ≤ budget p
  unfold budget
  omega

theorem budget_le {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    budget (play p m) ≤ budget p := by
  have h := spend v hm
  split at h <;> omega

theorem reset_strict {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have h := spend v hm
  simp only [reset,if_true] at h
  omega

theorem facing_initial : facingCount initial.pos = 8 := by decide
theorem budget_initial : budget initial.pos = 120 := by
  rw [budget, ChessResourceBudget.budget_initial, facing_initial]
  decide

end ChessFacingBudget


/-!
Switch costs in reachable games of chess.
Author @rdrd111 with Codex. The base file adapts @ipt01titus's proof of R2.H3
in PR 193336, exposing count, count_drop and stationary_loss.
-/

namespace ChessSwitch
open OMA.S_wp_first_move_advantage_in_chess
open ChessKingsPersist ChessFacingFiles ChessFacingBudget ChessCaptureHistory
open ChessResourceBudget (distance pawnMoves pawn_moves_le pawn_moves_strict)
open ChessPawnCaptureCost Finset

def Reset (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none

def Efficient (p : Position) (m : Move) : Prop :=
  budget p ≤ budget (play p m) + 1

theorem toll {p : Position} {m : Move} (hm : Legal p m) (v : Valid p) :
    facingCount p ≤ facingCount (play p m) +
        (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) :=
  count_drop (Facing p) (Facing (play p m)) m.src.1 m.dst.1 _ _ (fun _ => lost hm v.ep)

theorem costs (p : Position) (c : Color) :
    budget p = pawnMoves c p + pawnMoves c.other p + material p.board - facingCount p := by
  cases c <;> simp [budget, ChessResourceBudget.budget,Color.other,add_comm]

/-- A pawn at least two steps from promotion cannot disappear on somebody else's
move in a sequence that uses every unit of the corrected resource. -/
theorem protected_pawn {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (cheap : Efficient p m) {s : Square} {c : Color} (pawn : p.board s = some ⟨c,.pawn⟩)
    (far : 2 ≤ distance c s) (still : s ≠ m.src) :
    (play p m).board s = some ⟨c,.pawn⟩ := by
  by_contra gone
  obtain ⟨_,rfl,loc⟩ := stationary_loss hm v.ep still pawn gone
  have loss := toll hm v
  have opp := victim_distance hm pawn gone
  have own := pawn_moves_le hm p.turn
  unfold Efficient at cheap
  rw [costs p p.turn, costs (play p m) p.turn] at cheap
  by_cases diag : DiagonalPawn p m
  · have mat := diagonal_material v hm diag.1 diag.2
    have adv := pawn_moves_strict hm diag.1
    rw [if_pos diag] at loss
    split at loss <;> omega
  · have here := loc.resolve_right diag
    have mat := material_move hm
    rw [← here,pawn] at mat
    simp only [occupied] at mat
    rw [if_neg diag] at loss
    split at loss <;> omega

def Wall (p : Position) : Prop := ∀ f : Fin 8, p.board (f,1) = some ⟨.white,.pawn⟩

def Guard (p : Position) (s : Square) : Prop :=
  p.board s = some ⟨.black,.pawn⟩ ∧ 2 ≤ s.2.val

instance (p : Position) (s : Square) : Decidable (Guard p s) := by
  unfold Guard
  infer_instance

def guarded (p : Position) : ℤ := ∑ s : Square, if Guard p s then 1 else 0

def NoReset (c : Color) (p : Position) (m : Move) : Prop :=
  p.turn = c → ¬ Reset p m

theorem stationary {p : Position} {m : Move} {s : Square} {c : Color}
    (hm : Legal p m) (h : NoReset c p m) (pawn : p.board s = some ⟨c,.pawn⟩) :
    s ≠ m.src := by
  rintro rfl
  obtain ⟨pc, hs, turn,_⟩ := hm.1
  rw [pawn] at hs
  cases hs
  change c = p.turn at turn
  exact h turn.symm (.inl (by rw [pawn,turn]))

theorem wall_persists {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (cheap : Efficient p m) (w : Wall p) (no : NoReset .white p m) :
    Wall (play p m) := by
  intro f
  exact protected_pawn v hm cheap (w f) (by change 2 ≤ (7:ℤ) - 1; decide)
    (stationary hm no (w f))

theorem guard_still {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (cheap : Efficient p m) {s : Square} (g : Guard p s) (ne : s ≠ m.src) :
    Guard (play p m) s := by
  refine ⟨protected_pawn v hm cheap g.1 ?_ ne,g.2⟩
  have := g.2
  simp only [distance,ChessPawnHistory.advance,rankOf]
  omega

theorem guard_moves {p : Position} {m : Move} (hm : Legal p m)
    (w : Wall (play p m)) (g : Guard p m.src) :
    Guard (play p m) m.dst ∧ ¬ Guard p m.dst := by
  obtain ⟨pc,hs,turn,dst,how⟩ := hm.1
  rw [g.1] at hs
  cases hs
  change Color.black = p.turn at turn
  have own : p.board m.src = some ⟨p.turn,.pawn⟩ := by rw [← turn,g.1]
  have pm : PawnMove p m := by simpa using how
  have pos : 1 ≤ m.dst.2.val := by
    have start := g.2
    rcases pm.1 with h|h|h
    · have step := h.2.1
      simp only [← turn,rankOf,forward] at step
      omega
    · have step := h.2.2.1
      have square := congrArg Fin.val h.2.1
      norm_num [← turn,rankOf,forward,pawnRank] at step square
      omega
    · have step := h.1.2
      simp only [← turn,rankOf,forward] at step
      omega
  have last : m.dst.2 ≠ lastRank p.turn := by
    rw [← turn]
    change m.dst.2 ≠ (0 : Fin 8)
    omega
  have prom : m.promotion = none := by simpa [last] using pm.2
  have diff : m.dst.1 ≠ m.src.1 → (m.dst.1,m.src.2) ≠ m.dst := by
    intro _ e
    have rank := congrArg (fun x : Square => x.2.val) e
    change m.src.2.val = m.dst.2.val at rank
    rcases pm.1 with h|h|h
    · have step := h.2.1
      simp only [← turn,rankOf,forward] at step
      omega
    · have step := h.2.2.1
      simp only [← turn,rankOf,forward] at step
      omega
    · have step := h.1.2
      simp only [← turn,rankOf,forward] at step
      omega
  have arrival : (play p m).board m.dst = some ⟨.black,.pawn⟩ := by
    by_cases same : m.src.1 = m.dst.1
    · simp [play,own,← turn,prom,same]
    · have ne := diff (Ne.symm same)
      simp [play,g.1,← turn,prom,same]
      split <;> simp [Function.update_of_ne (Ne.symm ne)]
  have off : m.dst.2 ≠ 1 := by
    intro eq
    have wall : (play p m).board m.dst = some ⟨.white,.pawn⟩ := by
      simpa only [← eq] using w m.dst.1
    rw [arrival] at wall
    contradiction
  exact ⟨⟨arrival,by omega⟩,fun h => dst _ h.1 turn⟩

theorem guarded_mono {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (cheap : Efficient p m) (h : Wall (play p m) ∨ NoReset .black p m) :
    guarded p ≤ guarded (play p m) := by
  let f (q : Position) (s : Square) : ℤ := if Guard q s then 1 else 0
  have point (s : Square) (ne : s ≠ m.src) : f p s ≤ f (play p m) s := by
    by_cases g : Guard p s
    · simp [f,g,guard_still v hm cheap g ne]
    · simp only [f,g,if_false]
      split <;> decide
  change ∑ s, f p s ≤ ∑ s, f (play p m) s
  by_cases src : Guard p m.src
  · have w := h.resolve_right (fun no => stationary hm no src.1 rfl)
    obtain ⟨dst,empty⟩ := guard_moves hm w src
    have sep : m.dst ≠ m.src := fun eq => empty (eq.symm ▸ src)
    let a := (univ : Finset Square).erase m.src
    have rest := sum_le_sum (s := a.erase m.dst)
      (fun s hs => point s (mem_erase.mp (mem_erase.mp hs).2).1)
    have mem : m.dst ∈ a := mem_erase.mpr ⟨sep,mem_univ _⟩
    rw [← univ.sum_erase_add _ (mem_univ m.src),← univ.sum_erase_add (f (play p m)) (mem_univ m.src)]
    change (∑ s ∈ a, f p s) + _ ≤ (∑ s ∈ a, f (play p m) s) + _
    rw [← a.sum_erase_add _ mem,← a.sum_erase_add (f (play p m)) mem]
    have z : 0 ≤ f (play p m) m.src := by unfold f; split <;> decide
    have a1 : f p m.src = 1 := if_pos src
    have a2 : f p m.dst = 0 := if_neg empty
    have a3 : f (play p m) m.dst = 1 := if_pos dst
    omega
  · apply sum_le_sum
    intro s _
    by_cases e : s = m.src
    · subst s
      simp only [f,src,if_false]
      split <;> decide
    · exact point s e

theorem start : Wall initial.pos ∧ guarded initial.pos = 8 := by
  exact ⟨fun _ => rfl,by decide⟩

end ChessSwitch

namespace ChessSwitch
open OMA.S_wp_first_move_advantage_in_chess
open ChessKingsPersist ChessFacingFiles ChessFacingBudget ChessCaptureHistory Finset

def black : Option Piece → ℤ
  | none => 0
  | some pc => if pc.color = .black then 1 else 0

def stock (b : Board) : ℤ := ∑ s, black (b s)

theorem stock_bounds (p : Position) : guarded p ≤ stock p.board ∧ stock p.board ≤ material p.board := by
  constructor
  · apply sum_le_sum
    intro s _
    by_cases h : Guard p s
    · simp [black,h,h.1]
    · simp only [h,if_false]
      cases p.board s with
      | none => exact le_rfl
      | some pc => simp only [black]; split <;> decide
  · apply sum_le_sum
    intro s _
    cases p.board s with
    | none => exact le_rfl
    | some pc => simp only [black,occupied]; split <;> decide

theorem stock_update (b : Board) (s : Square) (v : Option Piece) :
    stock (Function.update b s v) = stock b + black v - black (b s) := by
  have rest : (∑ t ∈ univ.erase s, black (Function.update b s v t)) =
      ∑ t ∈ univ.erase s, black (b t) := by
    apply sum_congr rfl
    intro t ht
    rw [Function.update_of_ne (mem_erase.mp ht).1]
  unfold stock
  rw [← univ.sum_erase_add _ (mem_univ s), ← univ.sum_erase_add (fun t => black (b t)) (mem_univ s)]
  rw [rest,Function.update_self]
  omega

theorem rook_safe (b : Board) (a t : Square) (c : Color)
    (r : b a = some ⟨c,.rook⟩) (e : b t = none) :
    stock (Function.update (Function.update b a none) t (some ⟨c,.rook⟩)) = stock b := by
  have ne : t ≠ a := by rintro rfl; rw [r] at e; contradiction
  rw [stock_update,stock_update,Function.update_of_ne ne,e,r]
  omega

theorem stock_persists {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (no : NoReset .white p m) : stock (play p m).board = stock p.board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have zero : black (p.board m.dst) = 0 := by
    cases e : p.board m.dst with
    | none => rfl
    | some u =>
      have ne := dst u e
      have bt : p.turn = .black := by
        cases col : p.turn with
        | white => exact (no col (.inr (by simp [e]))).elim
        | black => rfl
      rw [bt] at ne
      simp [black,ne]
  have base : stock b₁ = stock p.board := by
    dsimp only [b₁]
    rw [stock_update,stock_update,Function.update_of_ne sep,zero,hs]
    cases h : m.promotion <;> simp [moved, hs,h,black]
  have ep : stock b₂ = stock p.board := by
    dsimp only [b₂]
    split
    · rename_i h
      obtain ⟨pawn,file,empty⟩ := h
      have bt : p.turn = .black := by
        cases col : p.turn with
        | white => exact (no col (.inl pawn)).elim
        | black => rfl
      have pm : PawnMove p m := by
        rw [pawn] at hs
        cases hs
        simpa using how
      have seen : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
        have bad : fileOf m.dst ≠ fileOf m.src := by
          intro eq
          apply file
          apply Fin.ext
          unfold fileOf at eq
          omega
        rcases pm.1 with h|h|⟨h,⟨_,bad',_⟩|u⟩
        · exact (bad h.1).elim
        · exact (bad h.1).elim
        · simp [empty] at bad'
        · exact ⟨h,u⟩
      have victim := v.ep _ _ seen.2 seen.1
      have dd : (m.dst.1,m.src.2) ≠ m.dst := by
        intro eq
        have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
        have step := seen.1.2
        simp only [bt,forward,rankOf] at step
        change (m.src.2.val : ℤ) = m.dst.2.val at rank
        omega
      have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
      have victim' : b₁ (m.dst.1,m.src.2) = some ⟨p.turn.other,.pawn⟩ := by
        simp [b₁, Function.update_of_ne dd,Function.update_of_ne ds,victim]
      rw [stock_update,base,victim',bt]
      simp [black,Color.other]
    · exact base
  rw [← ep]
  change stock (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) = _
  split
  · rename_i h
    obtain ⟨hk,src,des⟩ := h
    have castle := castle_short hm hk src des
    have off : b₂ = b₁ := by simp [b₂,hk]
    apply rook_safe
    · simpa [off,b₁,src,des,Function.update_apply] using castle.2.2.2.2.1
    · simpa [off,b₁,src,des,Function.update_apply] using castle.2.2.2.2.2.1
  · split
    · rename_i h
      obtain ⟨hk,src,des⟩ := h
      have castle := castle_long hm hk src des
      have off : b₂ = b₁ := by simp [b₂,hk]
      apply rook_safe
      · simpa [off,b₁,src,des,Function.update_apply] using castle.2.2.2.2.1
      · simpa [off,b₁,src,des,Function.update_apply] using castle.2.2.2.2.2.2.2.1
    · rfl

end ChessSwitch

/-!
The loss of three plies from the naive 118-segment bound.
We use two rules for the stop clock, 100 when a designated defender always
claims while able, 150 for arbitrary play. The proof treats them uniformly.
-/
namespace ChessSwitch
open OMA.S_wp_first_move_advantage_in_chess
open ChessKingsPersist ChessFacingBudget ChessCaptureHistory

/-- At every effective reset, the parity of the accumulated shortfall
records which side made that reset. -/
def slack (C : ℕ) (g : Game) : ℤ :=
  (C:ℤ) * (120 - budget g.pos) + g.clock - g.earlier.length

/-- An arithmetic invariant at all prefixes. The implications are nested,
so the last one applies also while the first two are active. -/
structure Track (C : ℕ) (g : Game) : Prop where
  valid : Valid g.pos
  even : g.pos.turn = .white ↔ g.earlier.length % 2 = 0
  nonneg : 0 ≤ slack C g
  wall : slack C g ≤ 0 → Wall g.pos
  pawns : slack C g ≤ 1 → 8 ≤ guarded g.pos
  men : slack C g ≤ 2 → 8 ≤ stock g.pos.board

theorem initial_track (C : ℕ) : Track C initial := by
  have zero : slack C initial = 0 := by
    rw [slack,budget_initial]
    simp [initial]
  refine ⟨initial_valid,by decide,zero.ge,fun _ => start.1,fun _ => start.2.ge,?_⟩
  exact fun _ => start.2.ge.trans (stock_bounds _).1

def Range (C : ℕ) : Prop := C = 100 ∨ C = 150

theorem slack_mono {g : Game} {m : Move} {C : ℕ} (size : Range C)
    (t : Track C g) (early : g.clock < C) (hm : Legal g.pos m) :
    slack C g ≤ slack C (g.next m) ∧ (slack C (g.next m) ≤ 2 → Efficient g.pos m) := by
  have b := budget_le t.valid hm
  have len : (g.next m).earlier.length = g.earlier.length + 1 := rfl
  have pos : (g.next m).pos = play g.pos m := rfl
  have d := t.nonneg
  by_cases reset : Reset g.pos m
  · have cost := reset_strict t.valid hm reset
    have tick : (g.next m).clock = 0 := by simpa [Game.next] using (show
        (if g.pos.board m.src = some ⟨g.pos.turn, .pawn⟩ ∨ g.pos.board m.dst ≠ none
          then 0 else g.clock + 1) = 0 from if_pos reset)
    unfold slack at *
    rw [pos,tick,len]
    unfold Efficient
    rcases size with rfl | rfl <;> norm_num at * <;> omega
  · have tick : (g.next m).clock = g.clock+1 := by
      unfold Reset at reset
      simp [Game.next, reset]
    unfold slack at *
    rw [pos,tick,len]
    unfold Efficient
    rcases size with rfl | rfl <;> norm_num at * <;> omega

theorem step {g : Game} {m : Move} {C : ℕ} (size : Range C)
    (t : Track C g) (early : g.clock < C) (hm : Legal g.pos m) :
    Track C (g.next m) := by
  have n := slack_mono size t early hm
  have mono := n.1
  have cheap := n.2
  have pos : (g.next m).pos = play g.pos m := rfl
  have len : (g.next m).earlier.length = g.earlier.length+1 := rfl
  have flip : (g.next m).pos.turn = g.pos.turn.other := rfl
  have parity := t.even
  have ev : (g.next m).pos.turn = .white ↔ (g.next m).earlier.length % 2 = 0 := by
    rw [len,flip]
    cases e : g.pos.turn <;> simp [e,Color.other] at parity ⊢ <;> omega
  have fresh (r : Reset g.pos m) :
      g.pos.turn = .white ↔ slack C (g.next m) % 2 = 1 := by
    have tick : (g.next m).clock = 0 := by
      unfold Reset at r
      simp [Game.next,r]
    rw [parity,slack,len,tick]
    rcases size with rfl | rfl <;> norm_num <;> omega
  have nonneg := t.nonneg.trans mono
  have wall (small : slack C (g.next m) ≤ 0) : Wall (g.next m).pos := by
    apply wall_persists t.valid hm (cheap (by omega)) (t.wall (mono.trans small))
    intro white reset
    have := (fresh reset).mp white
    omega
  have pawns (small : slack C (g.next m) ≤ 1) : 8 ≤ guarded (g.next m).pos := by
    apply le_trans (t.pawns (mono.trans small))
    apply guarded_mono t.valid hm (cheap (by omega))
    by_cases zero : slack C (g.next m) ≤ 0
    · exact .inl (wall zero)
    · apply Or.inr
      intro turn reset
      have := (fresh reset).mpr (by omega)
      rw [turn] at this
      contradiction
  refine ⟨next_valid t.valid hm,ev,nonneg,wall,pawns,?_⟩
  intro small
  by_cases one : slack C (g.next m) ≤ 1
  · exact (pawns one).trans (stock_bounds _).1
  have no : NoReset .white g.pos m := by
    intro white reset
    have := (fresh reset).mp white
    omega
  rw [pos,stock_persists t.valid hm no]
  exact t.men (mono.trans small)

/-- Before another move can be played, at least four plies of the naive
allowance are unavailable, including the last unit of the active segment. -/
theorem before_move {g : Game} {C : ℕ} (size : Range C) (t : Track C g)
    (alive : ¬ Dead g.pos) (early : g.clock < C) :
    g.earlier.length + 4 ≤ 118 * C := by
  have live : ¬ material g.pos.board ≤ 2 :=
    fun few => alive (dead_of_material_le_two t.valid few)
  have mat := material_le_budget g.pos
  have rich := (stock_bounds g.pos).2
  have d := t.nonneg
  by_cases few : slack C g ≤ 2
  · have := t.men few
    unfold slack at d
    rcases size with rfl | rfl <;> norm_num at * <;> omega
  · unfold slack at few
    rcases size with rfl | rfl <;> norm_num at * <;> omega

/-- All legal prefixes with the specified source clock cap. -/
inductive Prefix (C : ℕ) : Game → Prop where
  | start : Prefix C initial
  | move {g : Game} (m : Move) : Prefix C g → (∀ o, ¬ Ended g o) →
      g.clock < C → Legal g.pos m → Prefix C (g.next m)

theorem tracked {g : Game} {C : ℕ} (size : Range C) (h : Prefix C g) :
    Track C g := by
  induction h with
  | start => exact initial_track C
  | move _ _ _ early hm ih => exact step size ih early hm

theorem active_not_dead {g : Game} (active : ∀ o, ¬ Ended g o) : ¬ Dead g.pos := by
  have nm : ¬ Checkmate g.pos := fun mate => active _ (.inl ⟨mate,rfl⟩)
  exact fun dead => active .draw (.inr ⟨nm,rfl,.inr (.inl dead)⟩)

theorem length {g : Game} {C : ℕ} (size : Range C) (h : Prefix C g) :
    g.earlier.length + 3 ≤ 118 * C := by
  cases h with
  | start => rcases size with rfl | rfl <;> decide
  | move m pre active early hm =>
    exact before_move size (tracked size pre) (active_not_dead active) early

end ChessSwitch

/-! Full-game consequences of the three mandatory changes of tempo.
The defender is the player seeking to avoid a loss. -/

namespace ChessSwitch
open OMA.S_wp_first_move_advantage_in_chess

def Active (g : Game) : Prop := ∀ o, ¬ Ended g o

/-- Prefix without any optional claim. This also covers a game ending in a
mandatory terminal position or a shorter game stopped by either player. -/
inductive Played : Game → Prop where
  | start : Played initial
  | move {g : Game} (m : Move) : Played g → Active g → Legal g.pos m → Played (g.next m)

theorem all_prefixes {g : Game} (pre : Played g) : Prefix 150 g := by
  induction pre with
  | start => exact .start
  | @move g m _ active hm ih =>
    have nm : ¬ Checkmate g.pos := fun mate => active _ (.inl ⟨mate,rfl⟩)
    have early : g.clock < 150 := Nat.lt_of_not_ge
      (fun late => active .draw (.inr ⟨nm,rfl,.inr (.inr (.inr late))⟩))
    exact .move m ih active early hm

theorem mandatory_limit {g : Game} (pre : Played g) : g.earlier.length ≤ 17697 := by
  have := length (.inr rfl) (all_prefixes pre)
  omega

/-- The player defending against a loss never passes over an available claim. -/
inductive Defending (c : Color) : Game → Prop where
  | start : Defending c initial
  | move {g : Game} (m : Move) : Defending c g → Active g → (g.pos.turn = c → ¬ CanClaimDraw g) →
      Legal g.pos m → Defending c (g.next m)

theorem early {g : Game} {c : Color} (pre : Defending c g)
    (pass : g.pos.turn = c → ¬ CanClaimDraw g) : g.clock < 100 := by
  by_cases turn : g.pos.turn = c
  · exact Nat.lt_of_not_ge (fun late => pass turn (.inr (.inl late)))
  · cases pre with
    | start => decide
    | @move q m _ _ last hm =>
      have t : q.pos.turn = c := by
        change q.pos.turn.other ≠ c at turn
        cases e : q.pos.turn <;> cases c <;> simp_all [Color.other]
      exact Nat.lt_of_not_ge (fun late => last t (.inr (.inr ⟨m,hm,.inr late⟩)))

theorem defense_prefixes {g : Game} {c : Color} (pre : Defending c g) : Prefix 100 g := by
  induction pre with
  | start => exact .start
  | move m pre live pass hm ih => exact .move m ih live (early pre pass) hm

theorem defense_limit {g : Game} {c : Color} (pre : Defending c g) :
    g.earlier.length ≤ 11797 := by
  have := length (.inl rfl) (defense_prefixes pre)
  omega

theorem defense_ready {g : Game} {c : Color} (pre : Defending c g) (live : Active g)
    (pass : g.pos.turn = c → ¬ CanClaimDraw g) : g.earlier.length ≤ 11796 := by
  have := before_move (.inl rfl) (tracked (.inl rfl) (defense_prefixes pre))
    (active_not_dead live) (early pre pass)
  omega

def Safe (c : Color) (g : Game) : Prop := Guarantees c (fun o => o ≠ winOf c.other) g

/-- Bounded proof obligation. Zero fuel inspects nothing, each positive
level excludes present mate against the defender and accounts for replies. -/
def Hold (c : Color) : ℕ → Game → Prop
  | 0, _ => True
  | n+1, g => (Checkmate g.pos → g.pos.turn ≠ c) ∧
      (Active g → if g.pos.turn = c then
          CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ Hold c n (g.next m)
        else ∀ m, Legal g.pos m → Hold c n (g.next m))

theorem safe_hold {g : Game} {c : Color} (h : Safe c g) (n : ℕ) : Hold c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    rw [Hold]
    cases h with
    | ended ended ok =>
      refine ⟨?_,fun live => (live _ ended).elim⟩
      intro mate turn
      rcases ended with ⟨_,rfl⟩ | ⟨nm,_⟩
      · exact ok (by rw [turn])
      · exact nm mate
    | claim live turn claim _ =>
      refine ⟨fun mate => (live _ (.inl ⟨mate,rfl⟩)).elim,fun _ => ?_⟩
      rw [if_pos turn]
      exact .inl claim
    | move m live turn hm child =>
      refine ⟨fun mate => (live _ (.inl ⟨mate,rfl⟩)).elim,fun _ => ?_⟩
      rw [if_pos turn]
      exact .inr ⟨m,hm,ih child⟩
    | reply live turn _ all =>
      refine ⟨fun mate => (live _ (.inl ⟨mate,rfl⟩)).elim,fun _ => ?_⟩
      rw [if_neg turn]
      exact fun m hm => ih (all m hm)

def tests : Color → ℕ
  | .white => 11797
  | .black => 11798

theorem draw_ok (c : Color) : Outcome.draw ≠ winOf c.other := by
  cases c <;> simp [winOf,Color.other]

theorem hold_safe {c : Color} {g : Game} {n : ℕ} (h : Hold c n g)
    (pre : Defending c g) (fuel : tests c ≤ g.earlier.length + n) : Safe c g := by
  induction n generalizing g with
  | zero =>
    have le := defense_limit pre
    have white : c = .white := by cases c <;> simp_all [tests]; omega
    have late : 11797 ≤ g.earlier.length := by simpa [white,tests] using fuel
    have even := (tracked (.inl rfl) (defense_prefixes pre)).even
    have turn : g.pos.turn = .black := by
      cases ht : g.pos.turn with
      | black => rfl
      | white => have := even.mp ht; omega
    by_cases finished : ∃ o, Ended g o
    · obtain ⟨o,fin⟩ := finished
      apply Guarantees.ended fin
      rcases fin with ⟨_,rfl⟩ | ⟨_,rfl,_⟩
      · rw [turn,white]
        simp [winOf,Color.other]
      · exact draw_ok c
    · have live : Active g := fun o done => finished ⟨o,done⟩
      have := defense_ready pre live (fun eq => by rw [turn,white] at eq; contradiction)
      omega
  | succ n ih =>
    rw [Hold] at h
    obtain ⟨safe,cont⟩ := h
    by_cases finished : ∃ o, Ended g o
    · obtain ⟨o,fin⟩ := finished
      apply Guarantees.ended fin
      rcases fin with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
      · have diff := safe mate
        cases ht : g.pos.turn <;> cases c <;> simp_all [Color.other,winOf]
      · exact draw_ok c
    have live : Active g := fun o done => finished ⟨o,done⟩
    have go (m : Move) (hm : Legal g.pos m) (pass : g.pos.turn = c → ¬ CanClaimDraw g)
        (next : Hold c n (g.next m)) : Safe c (g.next m) := by
      apply ih next (.move m pre live pass hm)
      change tests c ≤ g.earlier.length + 1 + n
      omega
    specialize cont live
    by_cases turn : g.pos.turn = c
    · by_cases claim : CanClaimDraw g
      · exact .claim live turn claim (draw_ok c)
      rw [if_pos turn] at cont
      obtain ⟨m,hm,next⟩ := cont.resolve_left claim
      exact .move m live turn hm (go m hm (fun _ => claim) next)
    · rw [if_neg turn] at cont
      exact .reply live turn (fun _ => draw_ok c)
        (fun m hm => go m hm (fun e => (turn e).elim) (cont m hm))

theorem root_iff (c : Color) : Safe c initial ↔ Hold c (tests c) initial :=
  ⟨fun h => safe_hold h _,fun h => hold_safe h .start (by change tests c ≤ 0 + tests c; omega)⟩

theorem exact_reduction :
    (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
      Hold .white 11797 initial ∧ Hold .black 11798 initial :=
  and_congr (root_iff .white) (root_iff .black)

end ChessSwitch
