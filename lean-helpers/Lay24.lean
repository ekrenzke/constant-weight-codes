import Rook24
namespace Rook
open Finset
def row0 : Fin 5 → Word := ![{21, 0, 1, 2, 3}, {21, 4, 5, 6, 7}, {21, 8, 9, 10, 11}, {21, 12, 13, 14, 15}, {21, 16, 17, 18, 19}]
def col0 : Fin 5 → Word := ![{22, 4, 8, 12, 16}, {22, 0, 9, 13, 17}, {22, 1, 5, 14, 18}, {22, 2, 6, 10, 19}, {22, 3, 7, 11, 15}]
def row1 : Fin 5 → Word := ![{21, 0, 1, 2, 19}, {21, 3, 4, 5, 6}, {21, 7, 8, 9, 10}, {21, 11, 12, 13, 14}, {21, 15, 16, 17, 18}]
def col1 : Fin 5 → Word := ![{22, 7, 11, 15, 20}, {22, 3, 8, 12, 16}, {22, 0, 4, 13, 17}, {22, 1, 5, 9, 18}, {22, 2, 6, 10, 14}]
def row2 : Fin 5 → Word := ![{21, 0, 1, 2, 19}, {21, 3, 4, 5, 6}, {21, 7, 8, 9, 10}, {21, 11, 12, 13, 14}, {21, 15, 16, 17, 18}]
def col2 : Fin 5 → Word := ![{22, 0, 11, 15, 20}, {22, 3, 7, 12, 16}, {22, 4, 8, 13, 17}, {22, 1, 5, 9, 18}, {22, 2, 6, 10, 14}]
def grow (k : Fin 3) := ![row0,row1,row2] k
def gcol (k : Fin 3) := ![col0,col1,col2] k
def grid24 (k : Fin 3) : Code := univ.image (grow k) ∪ univ.image (gcol k)
def Rel24 (L M : Code) : Prop := ∃ e : Equiv.Perm Y, ∀ A ∈ M, A.map e.toEmbedding ∈ L
end Rook
