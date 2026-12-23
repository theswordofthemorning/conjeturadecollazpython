import CodexBTrasladoDeVeintinueve
/- Codex B · Una misma columna de viajeros pequeños frente a
   una columna de tachaduras por cada uno de los 6800 padres. -/
namespace CodexBUnaTachaduraEnCadaPadre
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (En)
open CodexBRedAmpliada (via)
open CodexBRedDePlazo (grupo)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBAisladoDeLasUves (aislado minimo)
open CodexBUnaSubfamiliaPorPadre (parte padre paso)
open CodexBCompaneroDeCadaPadre (fija llegada base obtiene)
open CodexBTrasladoDeVeintinueve (X Y b exponente movido lado final ruta)
open CodexBParejasDeSubfamilias (pareja tacha primero orden)
open CodexBRedPorPrimerCorte (separa)
open CodexBVentanaPorCortes (exacta contiene misma)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y d r c : ℕ}

def fila (r c x y d : ℕ) :=
  (∀ n, parte r c (Y y d n) ∧ aislado (Y y d n) ∧
    iterar (28+d) (Y y d n)=T (X x n) ∧ tacha (X x n) (Y y d n)) ∧
  d≤4649046198 ∧ 11≤b y d ∧ b y d≤30

theorem original (p : Padre r) (f : fija r c) (h : viajero x) (q : parte r c y)
    (g : llegada x y d) : pareja x y (27+d) (peso (27+d) (T y)) := by
  rw [pareja,show 27+d+1=28+d by omega]
  have v := via (padre p q)
  exact ⟨h,v,minimo (f.1.1 _ q),g.1,(separa _ _ _ _).mpr
    ⟨contiene v (by decide),g.2.2.2.1⟩,by rw [sumar];exact g.2.2.2.2,rfl⟩

theorem crece (p : Padre r) (f : fija r c) (h : viajero x) (q : parte r c y)
    (g : llegada x y d) (n : ℕ) : X x n<Y y d n := by
  have o := orden (original p f h q g)
  have e := (exponente (f.2 _ q) g).2.1
  have w := (primero (via (padre p q)) (27+d)).2
  rw [show 27+d+1=28+d by omega] at w
  have j : 3^29≤2^(27+d)*3^b y d := by
    apply le_trans _ (Nat.mul_le_mul_right _ o.le)
    rw [←pow_add,show peso (27+d) (T y)+b y d=29 by omega]
  exact Nat.add_lt_add_of_lt_of_le g.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ j))

theorem traslada (p : Padre r) (f : fija r c) (h : viajero x) (q : parte r c y)
    (g : llegada x y d) : fila r c x y d := by
  have a := f.2 _ q
  have l := (exponente a g).1
  refine ⟨fun n=>?_,g.2.1,l,by unfold b;omega⟩
  have u := lado q l n
  have v := via (padre p u)
  have t := f.1.1 _ u
  have j := crece p f h q g n
  have e := final h a g n
  have m := (movido h n).1
  have i : grupo 44 (X x n) (Y y d n) :=
    (exacta m v).mpr ⟨_,⟨1,contiene m (by decide),
      show iterar 1 (X x n)=T (X x n) by rw [iterar,iterar]⟩,28+d,ruta p f q g n,e⟩
  refine ⟨u,t,e,m,v,minimo t,j,i,fun k=>j.not_ge (k _ (.symm _ _ i)),?_⟩
  exact CodexBCincoDescartes.descarta ((by decide : 0<27).trans_le (grande m)) j (misma (.symm _ _ i))

theorem por_padre (p : Padre r) : ∃ c<paso, fija r c ∧
    ∀ x, viajero x → ∃ y d, fila r c x y d := by
  obtain ⟨c,l,f⟩ := base p
  refine ⟨c,l,f,fun x h=>?_⟩
  obtain ⟨y,d,q,g⟩ := obtiene f h
  exact ⟨y,d,traslada p f h q g⟩

theorem todos :
    ∃ C : {r // Padre r} → ℕ, (∀ r, C r<paso ∧ fija r.val (C r)) ∧
    ∀ x, viajero x → ∃ A D : {r // Padre r} → ℕ, ∀ r, fila r.val (C r) x (A r) (D r) := by
  have h (r : {r // Padre r}) := por_padre r.property
  choose C v using h
  refine ⟨C,fun r=>⟨(v r).1,(v r).2.1⟩,fun x p=>?_⟩
  choose A D t using fun r=>(v r).2.2 x p
  exact ⟨A,D,t⟩

theorem indice (p : En r y) (d n : ℕ) :
    Y y d n=P r (y/589824+2^(27+d)*3^b y d*n) := by
  have h := CodexBNudoDeV.origen p
  rw [Y,P,mul_add,←add_assoc,←show y=r+589824*(y/589824) from h]

end CodexBUnaTachaduraEnCadaPadre
#print axioms CodexBUnaTachaduraEnCadaPadre.crece
#print axioms CodexBUnaTachaduraEnCadaPadre.traslada
#print axioms CodexBUnaTachaduraEnCadaPadre.todos
#print axioms CodexBUnaTachaduraEnCadaPadre.indice
