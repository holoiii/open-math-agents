import Mathlib.Data.Tree.Basic

namespace AssociaTrees

/-- Number of internal nodes encountered when always taking the left child. -/
def spine : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l _ => spine l + 1

@[simp] theorem spine_nil : spine .nil = 0 := rfl
@[simp] theorem spine_node (v : Unit) (l r : BinaryTree Unit) :
    spine (.node v l r) = spine l+1 := rfl

theorem spine_le_nodes (t : BinaryTree Unit) : spine t ≤ t.numNodes := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node _ l r hl _ => simp only [spine,BinaryTree.numNodes]; omega

end AssociaTrees
