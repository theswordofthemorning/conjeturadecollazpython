import CodexBAgregarUnCeroTrasElPrimerUno

/- Codex B · R533. Con A igual a dos elevado a k, la primera separación dirigida cae en k para [2A,3A), en k+1 para [3A,4A−1) y a lo sumo en k+2 para 4A−1. -/
namespace CodexBLaHuellaDelMenorEnLosPrefijos
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (Banda menor llegada avanza paso_uno duplica anteriores grande impar banda indice)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso par doble agrega persiste impar_sufijo antes primero debajo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem baja (t : Menor n) (g : 2*2^k≤n) (v : n<3*2^k) :
    Primera k ∧ Falla k (n-2*2^k) := by
  have o := impar t
  have u : Falla k (n-2*2^k) := by
    refine ⟨by omega,by omega,anteriores t (by omega) (by omega),?_⟩
    rw [Nat.add_sub_of_le g]
    exact t.2.1
  exact ⟨primero t ⟨_,u⟩ (by omega),u⟩

theorem alta (t : Menor n) (g : 3*2^k≤n) (v : n+1<4*2^k) :
    Primera (k+1) ∧ Falla (k+1) (T n-4*2^k) := by
  have o := impar t
  have u : T n=(3*n+1)/2 := by rw [T,ite_eq_right (by omega)]
  have w : Falla (k+1) (T n-4*2^k) := by
    unfold Falla
    rw [pow_succ]
    refine ⟨by omega,by omega,anteriores t (by omega) (by omega),?_⟩
    rw [show 2*(2^k*2)+(T n-4*2^k)=T n by omega]
    exact fun h=>t.2.1 ((paso_uno n).mpr h)
  exact ⟨primero t ⟨_,w⟩ (by rw [pow_succ];omega),w⟩

theorem unos (t : Menor n) (v : n+1=4*2^k) :
    Falla (k+1) (2^k-1) ∨ Falla (k+2) (2^k-1) := by
  have h := grande t
  have o := impar t
  have a : T n=6*2^k-1 := by rw [T,ite_eq_right (by omega)];omega
  have b : T (T n)=9*2^k-1 := by rw [T,ite_eq_right (by omega)];omega
  have w : ¬LlegaA1 (9*2^k-1) := by
    rw [←b,←paso_uno,←paso_uno]
    exact t.2.1
  by_cases e : LlegaA1 (5*2^k-1)
  · right
    unfold Falla
    rw [show k+2=k+1+1 by omega,pow_succ,pow_succ,
      show 2^k*2*2+(2^k-1)=5*2^k-1 by omega,
      show 2*(2^k*2*2)+(2^k-1)=9*2^k-1 by omega]
    exact ⟨by omega,by omega,e,w⟩
  left
  unfold Falla
  rw [pow_succ,show 2*(2^k*2)+(2^k-1)=5*2^k-1 by omega]
  exact ⟨by omega,by omega,anteriores t (by omega) (by omega),e⟩

theorem marca (t : Menor n) (g : Banda n k) :
    Marca k ∨ Marca (k+1) ∨ Marca (k+2) := by
  unfold Banda at g
  by_cases v : n<3*2^k
  · exact Or.inl (baja t g.1 v).1.1
  by_cases l : n+1<4*2^k
  · exact Or.inr (Or.inl (alta t (by omega) l).1.1)
  rcases unos t (show n+1=4*2^k by omega) with u|u
  · exact Or.inr (Or.inl ⟨_,u⟩)
  exact Or.inr (Or.inr ⟨_,u⟩)

end CodexBLaHuellaDelMenorEnLosPrefijos
#print axioms CodexBLaHuellaDelMenorEnLosPrefijos.baja
#print axioms CodexBLaHuellaDelMenorEnLosPrefijos.alta
#print axioms CodexBLaHuellaDelMenorEnLosPrefijos.unos
#print axioms CodexBLaHuellaDelMenorEnLosPrefijos.marca
