import CodexBUnaTachaduraEnCadaPadre
import CodexBHendidura44

/- Codex B · Una columna a 71+d bits y b tritos bajo cada padre.
   En 44, la fila es un invariante completo de los 6800 cruces.
   En 45, infinitas filas tienen el mismo destino que 27. -/
namespace CodexBColumnasDePadres
open Salidas (T iterar)
open CodexBArranque (P Padre)
open CodexBRedDePlazo (grupo)
open CodexBRedAmpliada (via)
open CodexBUnaSubfamiliaPorPadre (parte padre paso)
open CodexBAisladoDeLasUves (aislado)
open CodexBCompaneroDeCadaPadre (fija)
open CodexBTrasladoDeVeintinueve (X Y b)
open CodexBUnaTachaduraEnCadaPadre (todos fila indice)
open CodexBHendidura44 (rama viaja separa infinitos)
open CodexBParejasDeSubfamilias (tacha)
open CodexBVentanaPorCortes (aumenta)
attribute [local irreducible] T iterar QuinceMenos.pendientes

abbrev Padres := {r // Padre r}

structure Columnas where
  C : Padres → ℕ
  A : Padres → ℕ
  D : Padres → ℕ
  fijaC : ∀ r, C r<paso ∧ fija r.val (C r)
  cruza : ∀ r, fila r.val (C r) (rama 0) (A r) (D r)

theorem hay : Nonempty Columnas := by
  obtain ⟨C,h,v⟩ := todos
  obtain ⟨A,D,g⟩ := v _ (viaja 0)
  exact ⟨C,A,D,h,g⟩

variable (K : Columnas) (r s : Padres) (n m : ℕ)
def num : ℕ := Y (K.A r) (K.D r) (2^44*n)
def tritos : ℕ := b (K.A r) (K.D r)
def bits : ℕ := 71+K.D r

theorem forma :
    num K r n=P r.val (K.A r/589824+2^(bits K r)*3^(tritos K r)*n) ∧
    71≤bits K r ∧ bits K r≤4649046269 ∧ 11≤tritos K r ∧ tritos K r≤30 := by
  obtain ⟨h,e,f,g⟩ := K.cruza r
  have m := (h 0).1
  rw [Y,mul_zero,mul_zero,add_zero] at m
  refine ⟨?_,by unfold bits; omega,by unfold bits;omega,f,g⟩
  rw [num,indice (padre r.property m),bits,tritos,show 71+K.D r=27+K.D r+44 by omega,
    pow_add 2 (27+K.D r)]
  unfold P
  ring

theorem cruces :
    parte r.val (K.C r) (num K r n) ∧ aislado (num K r n) ∧
    iterar (28+K.D r) (num K r n)=T (rama n) ∧ tacha (rama n) (num K r n) := by
  have h := (K.cruza r).1 (2^44*n)
  rw [show X (rama 0) (2^44*n)=rama n by unfold X rama P;ring] at h
  exact h

theorem lazo : grupo 44 (rama n) (num K r n) := (cruces K r n).2.2.2.2.2.2.2.1

theorem filas :
    grupo 44 (num K r n) (num K s m) ↔ n=m := by
  have h := lazo K r n
  have g := lazo K s m
  constructor
  · intro e
    exact (separa le_rfl).mp (.trans _ _ _ h (.trans _ _ _ e (.symm _ _ g)))
  rintro rfl
  exact .trans _ _ _ (.symm _ _ h) g

theorem cambia (N : ℕ) : ∃ j>N, ∀ p, grupo 45 (num K p j) 27 := by
  obtain ⟨j,h,q⟩ := infinitos N
  exact ⟨j,h,fun p=>.trans _ _ _ (.symm _ _ (aumenta (by decide : 44≤45) (lazo K p j))) q⟩

end CodexBColumnasDePadres
#print axioms CodexBColumnasDePadres.hay
#print axioms CodexBColumnasDePadres.forma
#print axioms CodexBColumnasDePadres.cruces
#print axioms CodexBColumnasDePadres.filas
#print axioms CodexBColumnasDePadres.cambia
